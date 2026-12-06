module

public import C185CutScan.Chart

@[expose] public section

/-! The original, observable overlapping collar scan. Both exact definitions
moved unchanged from the checked target's upstream modules. The common
statement surface supplies no claim about accuracy or sufficiency of the scan. -/
noncomputable section
open C185General C185Interior C185Scan C185Square C185Collar C185Multi

namespace C185CutScan

def collared (P : Pair) {N : ℕ} (w : Field N) : Labels P→ℕ :=
  fun u=>countScan u.val.2 w

def scanLaw (P : Pair) (N : ℕ) (v : Bool) (s : ℝ) : (Labels P→ℕ)→ℝ :=
  law (grid N (P v).μ) (collared P ∘ squareField N s)

end C185CutScan
end
