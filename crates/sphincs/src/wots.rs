//! WOTS+C signing, codeword validation and public-key recovery.

include!("wots/core.rs");

#[cfg(all(test, target_arch = "x86_64", target_feature = "sse2"))]
#[path = "formal_tests.rs"]
mod formal;
