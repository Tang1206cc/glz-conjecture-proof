module

public import GLZ.Arithmetic
meta import GLZ.CertificateLiteral

/-! Finite-order interior sign certificates, reduced by the Lean kernel. -/

@[expose] public section

namespace GLZ.Checked

open GLZ.Dyadic

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def data25 : List Point × List ℕ :=
  glz_row% (include_str ".."/".."/"data"/"probes-017-032.txt") for 25

private theorem row25 :
    ∃ (g : List Point) (m : List ℕ), orderCheck 25 (max 1 (2*25-399)) g m = true :=
  ⟨data25.1, data25.2, by decide +kernel⟩

private def data26 : List Point × List ℕ :=
  glz_row% (include_str ".."/".."/"data"/"probes-017-032.txt") for 26

private theorem row26 :
    ∃ (g : List Point) (m : List ℕ), orderCheck 26 (max 1 (2*26-399)) g m = true :=
  ⟨data26.1, data26.2, by decide +kernel⟩

private def data27 : List Point × List ℕ :=
  glz_row% (include_str ".."/".."/"data"/"probes-017-032.txt") for 27

private theorem row27 :
    ∃ (g : List Point) (m : List ℕ), orderCheck 27 (max 1 (2*27-399)) g m = true :=
  ⟨data27.1, data27.2, by decide +kernel⟩

private def data28 : List Point × List ℕ :=
  glz_row% (include_str ".."/".."/"data"/"probes-017-032.txt") for 28

private theorem row28 :
    ∃ (g : List Point) (m : List ℕ), orderCheck 28 (max 1 (2*28-399)) g m = true :=
  ⟨data28.1, data28.2, by decide +kernel⟩

theorem orders025028 {k : ℕ} (lo : 25 ≤ k) (hi : k ≤ 28) :
    ∃ (g : List Point) (m : List ℕ), orderCheck k (max 1 (2*k-399)) g m = true := by
  have h : k=25 ∨ k=26 ∨ k=27 ∨ k=28 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact row25
  · exact row26
  · exact row27
  · exact row28

end GLZ.Checked
