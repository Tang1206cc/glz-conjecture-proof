module

public import GLZ.Arithmetic
meta import GLZ.CertificateLiteral

/-! Finite-order interior sign certificates, reduced by the Lean kernel. -/

@[expose] public section

namespace GLZ.Checked

open GLZ.Dyadic

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def data21 : List Point × List ℕ :=
  glz_row% (include_str ".."/".."/"data"/"probes-017-032.txt") for 21

private theorem row21 :
    ∃ (g : List Point) (m : List ℕ), orderCheck 21 (max 1 (2*21-399)) g m = true :=
  ⟨data21.1, data21.2, by decide +kernel⟩

private def data22 : List Point × List ℕ :=
  glz_row% (include_str ".."/".."/"data"/"probes-017-032.txt") for 22

private theorem row22 :
    ∃ (g : List Point) (m : List ℕ), orderCheck 22 (max 1 (2*22-399)) g m = true :=
  ⟨data22.1, data22.2, by decide +kernel⟩

private def data23 : List Point × List ℕ :=
  glz_row% (include_str ".."/".."/"data"/"probes-017-032.txt") for 23

private theorem row23 :
    ∃ (g : List Point) (m : List ℕ), orderCheck 23 (max 1 (2*23-399)) g m = true :=
  ⟨data23.1, data23.2, by decide +kernel⟩

private def data24 : List Point × List ℕ :=
  glz_row% (include_str ".."/".."/"data"/"probes-017-032.txt") for 24

private theorem row24 :
    ∃ (g : List Point) (m : List ℕ), orderCheck 24 (max 1 (2*24-399)) g m = true :=
  ⟨data24.1, data24.2, by decide +kernel⟩

theorem orders021024 {k : ℕ} (lo : 21 ≤ k) (hi : k ≤ 24) :
    ∃ (g : List Point) (m : List ℕ), orderCheck k (max 1 (2*k-399)) g m = true := by
  have h : k=21 ∨ k=22 ∨ k=23 ∨ k=24 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact row21
  · exact row22
  · exact row23
  · exact row24

end GLZ.Checked
