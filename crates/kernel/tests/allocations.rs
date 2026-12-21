//! Boundary checks against arithmetic wider than the implementation.

use help_kernel::{allocate, crosses};

#[test]
fn every_small_split_conserves_both_inputs() {
    for incoming in 0..=255 {
        for available in 0..=255 {
            check(incoming, available);
        }
    }
}

fn check(incoming: u64, available: u64) {
    let a = allocate(incoming, available);
    let fill = u128::from(a.filled);
    assert_eq!(fill + u128::from(a.remaining), u128::from(incoming));
    assert_eq!(fill + u128::from(a.resting), u128::from(available));
    assert!(a.remaining == 0 || a.resting == 0);
}

#[test]
fn maximum_quantities_and_prices_are_exact() {
    let boundaries = [0, 1, 1 << 53, 1 << 63, u64::MAX - 1, u64::MAX];
    for a in boundaries {
        for b in boundaries {
            check(a, b);
            assert_eq!(crosses(true, a, b), b <= a);
            assert_eq!(crosses(false, a, b), a <= b);
        }
    }
}

#[test]
fn every_cut_on_a_page_including_exact_fills() {
    use help_kernel::{Maker, consume};

    let makers: Vec<_> = (0..64).map(|id| Maker { id, quantity: 3 }).collect();
    for size in 0..=makers.len() {
        for budget in 0..=195 {
            let cut = consume(budget, &makers[..size]);
            assert_eq!(u64::try_from(cut.closed), Ok((budget / 3).min(size as u64)));
            assert_eq!(
                cut.last_fill,
                if cut.closed == size { 0 } else { budget % 3 }
            );
        }
    }
}

#[test]
fn page_depth_never_wraps() {
    use help_kernel::append_depth;

    assert_eq!(append_depth(63, u64::MAX - 1, 1), Some(u64::MAX));
    assert_eq!(append_depth(63, u64::MAX, 1), None);
    assert_eq!(append_depth(64, 64, 1), None);
}
