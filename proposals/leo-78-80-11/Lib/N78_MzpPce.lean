import IGBlueprint.Lib.N78_MzpWit
import IGBlueprint.Lib.N78_MzpKer
import IGBlueprint.Lib.N78_MzpFbx

/-!
# Node 78.1, `cx_cond`: the equality for one pair of logarithms

`G0`: the good trials, a conull set. `fv`: the value of a trial, `0` if it does not succeed; `fv_same`: it is a function of `N78_Mxv.val`. `worth_reads`: if this function is known on
the values of the good trials, `worthT` of a field with `both` is read from the record and the four curves. The equality itself is in `N78_MzpTop`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N78_Mzp
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mxv
open IGBlueprint.Lib.N78_Mxf (Witness)
open IGBlueprint.Lib.N78_Mzf (both cxT worthT)
open IGBlueprint.Lib.N78_Mzi (FSet)

attribute [-instance] IGBlueprint.curveTopology

variable {p : PairParameters} {P : Measure DirectedPair} {e : Exp} {j : Bool} {sm sh : ℂ} {δ : Decor} {u D : ℝ} {Φ : (AnnularCut × Curve) × Curve × Curve → ℝ≥0∞}

/-- The good trials. -/
def G0 (p : PairParameters) (e : Exp) (j : Bool) : Set (DirectedPair × (Ray × Ray)) := {z | PGood j z.1 ∧ SeedM.Good z.1 ∧ ROk p e z}

theorem g0_conull (hp : p.good) (hP : OrderedResampling p P) (j : Bool) : N78_Mxf.Conull p P e (G0 p e j) := by
  intro S
  have := hP.1
  obtain ⟨κ, hκm, hκ⟩ := E3.kernel_of_source N78_TrlFin.halfRayConv hp S
  have hν : S.μ.map (fun ω => (S.X ω, S.Γ ω)) = P ⊗ₘ κ := E3.source_law S hκ
  have h1 := ae_of_ae_map (S.hX.prodMk S.hΓ) (p := fun z => ROk p e z) (by rw [hν]; exact ae_rok hp hP hκ)
  have h2 : ∀ᵐ ω ∂S.μ, PGood j (S.X ω) ∧ SeedM.Good (S.X ω) := ae_of_ae_map S.hX (p := fun x => PGood j x ∧ SeedM.Good x) (by
    rw [S.law]; exact (ae_pgood hP j).and (SeedM.ae_good p P hP))
  filter_upwards [h1, h2] with ω a1 a2 using ⟨a2.1, a2.2, a1⟩

/-- The value of a trial. -/
def fv (p : PairParameters) (e : Exp) (δ : Decor) (u D : ℝ) (j : Bool) (Φ : (AnnularCut × Curve) × Curve × Curve → ℝ≥0∞) (z : DirectedPair × (Ray × Ray)) : ℝ≥0∞ :=
  if Succeeds e δ u D z.1 z.2 then Φ (cxT p j (trialMap e δ u D z.1 z.2 0)) else 0

theorem tgood (hp : p.good) (hs : e.side false ≠ e.side true) {z : DirectedPair × (Ray × Ray)} (h : z ∈ G0 p e j) (hz : z ∈ Tr e j sm sh) : TGood e j sm sh z := by
  obtain ⟨h1, h2⟩ := tr_facts hp hs h.2.1 h.2.2 hz
  exact ⟨h.1, hz.1, fun i => (h1 i).1, h2⟩

/-- **The value of a good trial is a function of `val`.** -/
theorem fv_same (hp : p.good) (hs : e.side false ≠ e.side true) {z z' : DirectedPair × (Ray × Ray)} (h : z ∈ G0 p e j) (hz : z ∈ Tr e j sm sh)
    (h' : z' ∈ G0 p e j) (hz' : z' ∈ Tr e j sm sh) (hv : val e j sm sh z'.1 z'.2 = val e j sm sh z.1 z.2) : fv p e δ u D j Φ z' = fv p e δ u D j Φ z := by
  obtain ⟨x, γ⟩ := z
  obtain ⟨x', γ'⟩ := z'
  have t := tgood hp hs h hz
  have t' := tgood hp hs h' hz'
  obtain ⟨rfl, h2⟩ := same_trial t t' hv
  unfold fv
  dsimp only
  by_cases hS : Succeeds e δ u D x' γ
  · have hS' := succ_same h2 t'.2.2.1 t'.2.2.2 hS
    rw [ite_eq_left hS, ite_eq_left hS', cxT_same p h2 hS hS']
  · have hS' : ¬ Succeeds e δ u D x' γ' := fun h => hS (succ_same h2.symm t.2.2.1 t.2.2.2 h)
    rw [ite_eq_right hS, ite_eq_right hS']

/-- `condF` gives `both`. -/
theorem both_of (hs : e.side false ≠ e.side true) {x : DirectedPair} (hG : SeedM.Good (sj j x)) (hL : Logs e j (pr x j) sm sh) {h : HField}
    (hF : h ∈ FSet condF p j (near e j (!j)) sm sh (pr x j)) : both p e j x h := by
  obtain ⟨-, l1, l2⟩ := logs_lens hG hL
  obtain ⟨-, ⟨f1, y, f2⟩, -⟩ := hF
  have hzH : N78_Mxy.zH e j x = gapSeed (heldLift (pr x j)) sh := by unfold N78_Mxy.zH N78_Mxf.pointAtSeed; rw [l2]
  have hzM : N78_Mxy.zM e j x = gapSeed (heldLift (pr x j)) sm := by unfold N78_Mxy.zM N78_Mxf.pointAtSeed; rw [l1]
  refine ⟨?_, y, ?_⟩
  · unfold N78_Myu.JoinedAt; rw [hzM]; exact f1.2
  · unfold N78_Mzf.heldRay; rw [hzH, ← flag_other hs]; exact f2

/-- What is used of the field. -/
def HOk (p : PairParameters) (j : Bool) (z : ℂ) (θ : ℝ) (h : HField) : Prop :=
  (graphPath p.q (movingWord p j) h).Simple ∧ N28_2Fin.Fine (around hWin z) (seedLine p.q (movingWord p j) z θ h)

theorem ae_hok (hp : p.good) (j : Bool) {z : ℂ} (hz : z ∈ H) (θ : ℝ) : ∀ᵐ h ∂(movingWord p j).field p.q, HOk p j z θ h := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have h1 := N62_2Fin.ae_wlk (θ := θ) hk (N7_1H.stepsOf_valid p.q (movingWord p j)) hz
  rw [N78_Mom.law_eq] at h1
  filter_upwards [h1, N78_Mom.ae_chordX hk (N78_Mpk.moving_legal hp j)] with h ⟨q, a1⟩ a2
  exact ⟨a2.1, by rw [N78_Mzi.seedLine_eq hz]; exact a1.fine⟩

/-- **`worthT` is read from the record and the four curves.** -/
theorem worth_reads (hp : p.good) (hs : e.side false ≠ e.side true) {G : Set (DirectedPair × (Ray × Ray))} (hG0 : G ⊆ G0 p e j)
    {Φ' : (Curve × (ℕ → Curve)) × Four → ℝ≥0∞} {E : Set ((Curve × (ℕ → Curve)) × Four)}
    (hE : ∀ w ∈ E, ∃ z ∈ G ∩ Tr e j sm sh, val e j sm sh z.1 z.2 = w ∧ Φ' w = fv p e δ u D j Φ z)
    {x : DirectedPair} (hG : SeedM.Good (sj j x)) (hL : Logs e j (pr x j) sm sh) {h : HField}
    (hh : HOk p j (gapSeed (heldLift (pr x j)) sh) (turn p j (e.side j)) h)
    (hm : h ∈ FSet condF p j (near e j (!j)) sm sh (pr x j) → (rec j sm x, two p j (near e j (!j)) sm sh (pr x j) h) ∈ E) :
    (if both p e j x h then worthT p e δ u D j G Φ x h else 0) =
      (FSet condF p j (near e j (!j)) sm sh (pr x j)).indicator (fun h => Φ' (rec j sm x, two p j (near e j (!j)) sm sh (pr x j) h)) h := by
  have key : ∀ x' γ, both p e j x h → Witness p e δ u D j G x h x' γ →
      val e j sm sh x' γ = (rec j sm x, two p j (near e j (!j)) sm sh (pr x j) h) ∧ h ∈ FSet condF p j (near e j (!j)) sm sh (pr x j) := fun x' γ hb hW =>
    have hg := hG0 hW.1
    witness_reads hp hG hL hh.1 hh.2 hb hg.1.1 hg.2.1 hg.2.2 hW
  by_cases hF : h ∈ FSet condF p j (near e j (!j)) sm sh (pr x j)
  · have hb := both_of hs hG hL hF
    rw [ite_eq_left hb, indicator_of_mem hF]
    obtain ⟨z, ⟨z1, z2⟩, z3, z4⟩ := hE _ (hm hF)
    rw [z4]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun x' => iSup_le fun γ => iSup_le fun hW => ?_
      have hS := hW.2.1
      have hg := hG0 hW.1
      have hT : (x', γ) ∈ Tr e j sm sh := base_tr hp hg.2.2 hS.1 (by show Same (pr x' j) sm sh; rw [hW.2.2.1]; exact hL.2.2)
      have h1 := fv_same (δ := δ) (u := u) (D := D) (Φ := Φ) hp hs (hG0 z1) z2 hg hT ((key x' γ hb hW).1.trans z3.symm)
      rw [← h1]
      unfold fv
      rw [ite_eq_left (show Succeeds e δ u D (x', γ).1 (x', γ).2 from hS)]
    · unfold fv
      split_ifs with hS
      · exact le_iSup_of_le z.1 (le_iSup_of_le z.2 (le_iSup_of_le (piece_witness hG hL z1 hS z3) le_rfl))
      · exact zero_le
  · rw [indicator_of_notMem hF]
    split_ifs with hb
    · refine le_antisymm (iSup_le fun x' => iSup_le fun γ => iSup_le fun hW => absurd (key x' γ hb hW).2 hF) zero_le
    · rfl

theorem cxT_noise (p : PairParameters) (e : Exp) (δ : Decor) (u D : ℝ) (j : Bool) (x : DirectedPair) (γ : Ray × Ray) (v : ℝ) :
    cxT p j (trialMap e δ u D x γ v) = cxT p j (trialMap e δ u D x γ 0) := by
  unfold trialMap
  split_ifs
  · exact cxT_congr p rfl rfl
  · rfl

end IGBlueprint.Lib.N78_Mzp
