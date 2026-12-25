import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Nat.Nth
import Mathlib.NumberTheory.PrimeCounting

def rocSpanTriple (q p r : ℕ) : Prop :=
  q.Prime ∧ p.Prime ∧ r.Prime ∧ q < p ∧ p < r ∧
  (∀ m : ℕ, q < m → m < p → ¬ m.Prime) ∧
  (∀ m : ℕ, p < m → m < r → ¬ m.Prime)

def rocShortSpan (p : ℕ) : Prop :=
  ∃ q r : ℕ, rocSpanTriple q p r ∧
    (r : ℝ) - (q : ℝ) < 2 * Real.log (p : ℝ)

def rocSpanList : List ℕ :=
  [41,43,59,61,71,73,101,103,107,109,137,151,163,167,179,193,197,227,
   229,233,239,269,271,277,281,311,313,349,353,379,383,419,421,431,433,
   439,443,457,461,463,487,491,499,503,563,569,571,593,599,601,607,613,617,641,643,647,653]

def wishpool_target_prop : Prop :=
  rocSpanList.length = 57 ∧
  (∀ i j : ℕ, i < j → j < 57 → rocSpanList.getD i 0 < rocSpanList.getD j 0) ∧
  (∀ p : ℕ, p ∈ rocSpanList ↔ p ≤ 653 ∧ rocShortSpan p)
