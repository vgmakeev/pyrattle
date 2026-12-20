"""Probe the installed PyO3 checker under the same trust policy as replay."""

from pyrattle_verify.backend import prove


def test_mounted_standard_modules():
    source = """from std.List use List
from std.Option use Option, some
from std.Nat use ℕ, zero
from std.Int use ℤ, pos
from native.Int use of_nat
from std.Path use ◌≡◌, refl

goal0 : List ℤ → Option (List ℤ)
goal0 xs = some xs

abbrev goal1 : ℕ → ℤ
goal1 n = pos n

goal2 : goal1 zero ≡ pos zero
goal2 = refl
"""
    result = prove(source, 3)
    assert result["status"] == "proven", result


def test_native_tactics():
    source = """from native.Int use ℤ, ring_laws, 𝟘, ◌+◌
from std.Path use ◌≡◌

goal0 : (x y : ℤ) → x ≡ y → y ≡ x
goal0 x y h = grind_qf

goal1 : (x y : ℤ) → x ≡ y → y ≡ x
goal1 x y h = grind

goal2 : (x : ℤ) → x + 𝟘 ≡ x
goal2 x = simp ring_laws
"""
    result = prove(source, 3)
    assert result["status"] == "proven", result
