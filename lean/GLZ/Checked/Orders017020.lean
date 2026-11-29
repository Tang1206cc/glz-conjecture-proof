module

public import GLZ.Arithmetic
meta import GLZ.CertificateLiteral

/-! Finite-order interior sign certificates, reduced by the Lean kernel. -/

@[expose] public section

namespace GLZ.Checked

open GLZ.Dyadic

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def data17 : List Point × List ℕ :=
  glz_row% (include_str ".."/".."/"data"/"probes-017-032.txt") for 17

private theorem row17 :
    ∃ (g : List Point) (m : List ℕ), orderCheck 17 (max 1 (2*17-399)) g m = true :=
  ⟨data17.1, data17.2, by decide +kernel⟩

private def data18 : List Point × List ℕ :=
  glz_row% (include_str ".."/".."/"data"/"probes-017-032.txt") for 18

private theorem row18 :
    ∃ (g : List Point) (m : List ℕ), orderCheck 18 (max 1 (2*18-399)) g m = true :=
  ⟨data18.1, data18.2, by decide +kernel⟩

private def data19 : List Point × List ℕ :=
  glz_row% (include_str ".."/".."/"data"/"probes-017-032.txt") for 19

private theorem row19 :
    ∃ (g : List Point) (m : List ℕ), orderCheck 19 (max 1 (2*19-399)) g m = true :=
  ⟨data19.1, data19.2, by decide +kernel⟩

private def data20 : List Point × List ℕ :=
  glz_row% (include_str ".."/".."/"data"/"probes-017-032.txt") for 20

private theorem row20 :
    ∃ (g : List Point) (m : List ℕ), orderCheck 20 (max 1 (2*20-399)) g m = true :=
  ⟨data20.1, data20.2, by decide +kernel⟩

theorem orders017020 {k : ℕ} (lo : 17 ≤ k) (hi : k ≤ 20) :
    ∃ (g : List Point) (m : List ℕ), orderCheck k (max 1 (2*k-399)) g m = true := by
  have h : k=17 ∨ k=18 ∨ k=19 ∨ k=20 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact row17
  · exact row18
  · exact row19
  · exact row20

end GLZ.Checked
