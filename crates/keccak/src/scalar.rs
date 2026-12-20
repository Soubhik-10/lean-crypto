//! The 24-round `Keccak-f[1600]` permutation with fixed lane operations.

const ROUND_CONSTANTS: [u64; 24] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808a,
    0x8000000080008000,
    0x000000000000808b,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008a,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000a,
    0x000000008000808b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];

#[inline]
pub(crate) fn permute(state: &mut [u64; 25]) {
    let [
        mut a0,
        mut a1,
        mut a2,
        mut a3,
        mut a4,
        mut a5,
        mut a6,
        mut a7,
        mut a8,
        mut a9,
        mut a10,
        mut a11,
        mut a12,
        mut a13,
        mut a14,
        mut a15,
        mut a16,
        mut a17,
        mut a18,
        mut a19,
        mut a20,
        mut a21,
        mut a22,
        mut a23,
        mut a24,
    ] = *state;

    macro_rules! theta {
        ($d:ident; $($lane:ident),+) => { $($lane ^= $d;)+ };
    }
    macro_rules! chi {
        ($a:ident, $b:ident, $c:ident, $d:ident, $e:ident) => {{
            let (a, b, c, d, e) = ($a, $b, $c, $d, $e);
            $a = a ^ (!b & c);
            $b = b ^ (!c & d);
            $c = c ^ (!d & e);
            $d = d ^ (!e & a);
            $e = e ^ (!a & b);
        }};
    }

    for rc in ROUND_CONSTANTS {
        let c0 = a0 ^ a5 ^ a10 ^ a15 ^ a20;
        let c1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;
        let c2 = a2 ^ a7 ^ a12 ^ a17 ^ a22;
        let c3 = a3 ^ a8 ^ a13 ^ a18 ^ a23;
        let c4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;
        let d0 = c4 ^ c1.rotate_left(1);
        let d1 = c0 ^ c2.rotate_left(1);
        let d2 = c1 ^ c3.rotate_left(1);
        let d3 = c2 ^ c4.rotate_left(1);
        let d4 = c3 ^ c0.rotate_left(1);
        theta!(d0; a0, a5, a10, a15, a20);
        theta!(d1; a1, a6, a11, a16, a21);
        theta!(d2; a2, a7, a12, a17, a22);
        theta!(d3; a3, a8, a13, a18, a23);
        theta!(d4; a4, a9, a14, a19, a24);

        // Rho and pi form one cycle across the 24 non-origin lanes.
        let mut previous = a1;
        macro_rules! rho_pi {
            ($lane:ident, $rotation:literal) => {{
                let next = $lane;
                $lane = previous.rotate_left($rotation);
                previous = next;
            }};
        }
        rho_pi!(a10, 1);
        rho_pi!(a7, 3);
        rho_pi!(a11, 6);
        rho_pi!(a17, 10);
        rho_pi!(a18, 15);
        rho_pi!(a3, 21);
        rho_pi!(a5, 28);
        rho_pi!(a16, 36);
        rho_pi!(a8, 45);
        rho_pi!(a21, 55);
        rho_pi!(a24, 2);
        rho_pi!(a4, 14);
        rho_pi!(a15, 27);
        rho_pi!(a23, 41);
        rho_pi!(a19, 56);
        rho_pi!(a13, 8);
        rho_pi!(a12, 25);
        rho_pi!(a2, 43);
        rho_pi!(a20, 62);
        rho_pi!(a14, 18);
        rho_pi!(a22, 39);
        rho_pi!(a9, 61);
        rho_pi!(a6, 20);
        a1 = previous.rotate_left(44);

        chi!(a0, a1, a2, a3, a4);
        chi!(a5, a6, a7, a8, a9);
        chi!(a10, a11, a12, a13, a14);
        chi!(a15, a16, a17, a18, a19);
        chi!(a20, a21, a22, a23, a24);
        a0 ^= rc;
    }

    *state = [
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24,
    ];
}
