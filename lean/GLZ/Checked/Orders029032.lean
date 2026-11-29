module

public import GLZ.Checkpoints.C025032
meta import GLZ.CertificateLiteral

/-! Finite-order interior sign certificates, reduced by the Lean kernel. -/

@[expose] public section

namespace GLZ.Checked

open GLZ.Dyadic

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def data29 : List Point × List ℕ :=
  glz_row% (include_str ".."/".."/"data"/"probes-017-032.txt") for 29

private theorem row29 :
    ∃ (g : List Point) (m : List ℕ), orderCheck 29 (max 1 (2*29-399)) g m = true :=
  ⟨data29.1, data29.2, orderCheck_of_checkpoint Checkpoints.valid29 (by decide +kernel)⟩

private def data30 : List Point × List ℕ :=
  glz_row% (include_str ".."/".."/"data"/"probes-017-032.txt") for 30

private theorem row30 :
    ∃ (g : List Point) (m : List ℕ), orderCheck 30 (max 1 (2*30-399)) g m = true :=
  ⟨data30.1, data30.2, orderCheck_of_checkpoint Checkpoints.valid30 (by decide +kernel)⟩

private def data31 : List Point × List ℕ :=
  glz_row% (include_str ".."/".."/"data"/"probes-017-032.txt") for 31

private theorem row31 :
    ∃ (g : List Point) (m : List ℕ), orderCheck 31 (max 1 (2*31-399)) g m = true :=
  ⟨data31.1, data31.2, orderCheck_of_checkpoint Checkpoints.valid31 (by decide +kernel)⟩

private def data32 : List Point × List ℕ :=
  glz_row% (include_str ".."/".."/"data"/"probes-017-032.txt") for 32

private theorem row32 :
    ∃ (g : List Point) (m : List ℕ), orderCheck 32 (max 1 (2*32-399)) g m = true :=
  ⟨data32.1, data32.2, orderCheck_of_checkpoint Checkpoints.valid32 (by decide +kernel)⟩

theorem orders029032 {k : ℕ} (lo : 29 ≤ k) (hi : k ≤ 32) :
    ∃ (g : List Point) (m : List ℕ), orderCheck k (max 1 (2*k-399)) g m = true := by
  have h : k=29 ∨ k=30 ∨ k=31 ∨ k=32 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact row29
  · exact row30
  · exact row31
  · exact row32

end GLZ.Checked
