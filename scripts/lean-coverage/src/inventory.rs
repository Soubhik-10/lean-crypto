use proc_macro2::{TokenStream, TokenTree};
use std::collections::BTreeSet;
use syn::{Attribute, Meta, Token, punctuated::Punctuated, visit::Visit};

// A cfg(any(test, production_feature)) definition still belongs in the denominator.
fn requires_test(meta: &Meta) -> bool {
    if meta.path().is_ident("test") {
        return true;
    }
    let Meta::List(list) = meta else { return false };
    let Ok(items) = list.parse_args_with(Punctuated::<Meta, Token![,]>::parse_terminated) else {
        return false;
    };
    (list.path.is_ident("all") && items.iter().any(requires_test))
        || (list.path.is_ident("any") && items.iter().all(requires_test))
}

fn test_only(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|attr| {
        attr.path().is_ident("test")
            || attr.path().is_ident("bench")
            || (attr.path().is_ident("cfg")
                && attr.parse_args::<Meta>().is_ok_and(|m| requires_test(&m)))
    })
}

#[derive(Default)]
struct Functions(BTreeSet<String>);

impl Functions {
    // Distinguish methods with the same name and alternative cfg implementations.
    fn record(&mut self, name: &str) {
        if self.0.insert(name.to_string()) {
            return;
        }
        for i in 2.. {
            if self.0.insert(format!("{name}#{i}")) {
                return;
            }
        }
    }

    // Count source templates once, without expanding or executing macros.
    fn template(&mut self, tokens: TokenStream) {
        let mut iter = tokens.into_iter().peekable();
        while let Some(token) = iter.next() {
            match token {
                TokenTree::Group(g) => self.template(g.stream()),
                TokenTree::Ident(id) if id == "fn" => {
                    if let Some(TokenTree::Ident(name)) = iter.peek() {
                        self.record(&name.to_string());
                    }
                }
                _ => {}
            }
        }
    }
}

impl<'ast> Visit<'ast> for Functions {
    fn visit_item(&mut self, item: &'ast syn::Item) {
        use syn::Item::*;
        match item {
            Mod(m) if test_only(&m.attrs) => return,
            Impl(i) if test_only(&i.attrs) => return,
            Trait(t) if test_only(&t.attrs) => return,
            Fn(f) if test_only(&f.attrs) => return,
            Fn(f) => self.record(&f.sig.ident.to_string()),
            Macro(m) if m.mac.path.is_ident("macro_rules") && !test_only(&m.attrs) => {
                self.template(m.mac.tokens.clone());
            }
            _ => {}
        }
        syn::visit::visit_item(self, item);
    }

    fn visit_impl_item_fn(&mut self, f: &'ast syn::ImplItemFn) {
        if !test_only(&f.attrs) {
            self.record(&f.sig.ident.to_string());
            self.visit_block(&f.block);
        }
    }

    fn visit_trait_item_fn(&mut self, f: &'ast syn::TraitItemFn) {
        if let Some(block) = &f.default
            && !test_only(&f.attrs)
        {
            self.record(&f.sig.ident.to_string());
            self.visit_block(block);
        }
    }
}

pub fn functions(source: &str) -> syn::Result<BTreeSet<String>> {
    let file = syn::parse_file(source)?;
    let mut functions = Functions::default();
    if !test_only(&file.attrs) {
        functions.visit_file(&file);
    }
    Ok(functions.0)
}

#[test]
fn counts_source_definitions_without_test_code_or_expansion() {
    let source = r#"
        trait T { fn declared(); fn defaulted() {} }
        impl T for X { fn declared() { fn nested() {} } }
        #[cfg(any(test, feature = "fast"))] fn run() {}
        #[cfg(not(feature = "fast"))] fn run() {}
        #[cfg(all(test, target_arch = "x86_64"))] mod tests { fn helper() {} }
        #[test] fn test_entry() {}
        macro_rules! wrap { ($t:ty) => { impl $t { fn sign() {} } } }
        wrap!(X); wrap!(Y);
        const _: &str = "fn fake() {}";
    "#;
    let names: Vec<_> = functions(source).unwrap().into_iter().collect();
    assert_eq!(
        names,
        ["declared", "defaulted", "nested", "run", "run#2", "sign"]
    );
}
