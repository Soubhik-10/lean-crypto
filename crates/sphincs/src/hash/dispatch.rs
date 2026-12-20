//! Batch selection shared with the end-to-end benchmark.

cpufeatures::new!(avx512_available, "avx2", "avx512f", "avx512vl");

// Native AVX-512 builds already optimize the existing four-lane backend well.
pub(super) const fn wide_batches(node_bytes: usize) -> bool {
    node_bytes == 20
        && !cfg!(all(
            target_feature = "avx2",
            target_feature = "avx512f",
            target_feature = "avx512vl"
        ))
}

#[inline(always)]
pub(super) fn uses_avx512(node_bytes: usize) -> bool {
    wide_batches(node_bytes) && avx512_available::get()
}
