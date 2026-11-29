module

public import GLZ.Remaining

/-! Gessel–Lin–Zeng Conjecture 15 holds at every order. -/

@[expose] public section

namespace GLZ

theorem conjecture15 : Conjecture15 := by
  apply conjecture15_of_remaining_finite_checks
  intro h i hh _ hk hN
  have ht : checkedThrough = 398 := rfl
  omega

end GLZ
