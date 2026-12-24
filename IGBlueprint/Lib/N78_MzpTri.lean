import IGBlueprint.Lib.N78_MzpCnd
import IGBlueprint.Lib.N78_MzpInj
import IGBlueprint.Lib.N78_BaxSmp
import IGBlueprint.Lib.N78_BonLen
import IGBlueprint.Lib.N78_BaxLim

/-!
# Node 78.1, `cx_cond`: the trials with two landings of gap zero, and the exact law

`Tr`: the trials whose two rays land on their half lines with gap zero. `tr_facts`: almost every trial in `Tr` has `Landed` and `GapZero`; `succ_tr`: a success is in `Tr`.
**`law_exact`**: the law of the fields with `condF` IS the law of the trials in `Tr`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzp
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mxv
open IGBlueprint.Lib.N78_Myv (Lnd lnd_meas)
open IGBlueprint.Lib.N78_Gpz (land Idx Reg idx_seed reg_nice wanted)
open IGBlueprint.Lib.N78_Mzi (FSet DomB piece_lawB)

attribute [-instance] IGBlueprint.curveTopology

local notation "Vw" => IGBlueprint.around IGBlueprint.hWin Complex.I

variable {p : PairParameters} {P : Measure DirectedPair} {e : Exp} {j : Bool} {sm sh : ℂ}

/-- The two landings of gap zero, for a regular ray. -/
theorem lnd_iff {q : ℝ} (hk : flowing q) (pos : Bool) {u : ℂ} (hu : u.im = 1) {γ : Ray} (h1 : γ ∈ Reg q) (h2 : ∀ i, γ i ∈ N22_1.PrefixRegular) :
    LandsGapZero u pos γ ↔ (u, γ) ∈ Lnd pos := by
  have hV : around hWin u = Vw := around_height hu
  have hn := reg_nice hk h1
  have hl := fun w => lands_iff (V := fun i => exhauster Vw i) (u := u) (fun i => by rw [hV]) (fun i => (h2 i).1) w
  have hi : ∀ y : ℝ, (if pos then 0 < y else y < 0) → (if 0 < y then (0:ℤ) else 1) = if pos then 0 else 1 := fun y hy => by
    cases pos
    · rw [ite_eq_right (not_lt.2 (le_of_lt (show y < 0 from hy)))]; rfl
    · rw [ite_eq_left (show 0 < y from hy)]; rfl
  refine ⟨fun ⟨y, a1, a2, a3⟩ => ?_, fun ⟨a1, a2, a3⟩ => ?_⟩
  · have e := N78_Msm.land_seed hu hn a2
    show (if pos then 0 < land γ + u.re else land γ + u.re < 0) ∧ LandsQ _ γ u (realPt (land γ + u.re)) ∧ Idx _ γ
    rw [e]
    exact ⟨a1, (hl _).1 a2, by rw [hi _ a1] at a3; exact (idx_seed hu hn a2 _).1 a3⟩
  · have a4 := (hl _).2 a2
    exact ⟨_, a1, a4, by rw [hi _ a1]; exact (idx_seed hu hn a4 _).2 a3⟩

/-- What is used of the rays of a trial. -/
def ROk (p : PairParameters) (e : Exp) (z : DirectedPair × (Ray × Ray)) : Prop := ∀ i, (∃ l, lensProp e z.1 i l) →
  rayOf z.2 i ∈ Reg p.q ∧ (∀ m, rayOf z.2 i m ∈ N22_1.PrefixRegular) ∧ N28_2Fin.Fine Vw (rayOf z.2 i)

theorem ae_rok (hp : p.good) (hP : OrderedResampling p P) {κ : Kernel DirectedPair (Ray × Ray)} [hκm : IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂P, κ x = (auxLaw p e x false).prod (auxLaw p e x true)) : ∀ᵐ z ∂(P ⊗ₘ κ), ROk p e z := by
  have s : E3.Setting p P e κ := ⟨hp, hP, inferInstance, hκ⟩
  refine ae_all_iff.2 fun i => ?_
  have h1 := N78_Gpz.ae_rays s i ((N78_Gpz.measurableSet_reg ⟨hp.1.1, hp.1.2⟩).inter RayW.measurableSet_regular) fun x hx =>
    show ∀ᵐ γ ∂sideRayLaw p (e.side i) i (chartSeed e x i), _ from (N78_Msm.side_reg hp (e.side i) i (E3.seed_height hx)).mono fun _ h => h
  filter_upwards [h1, N78_Bax.ae_nice_kernel p P e κ s i] with z a1 a2 hl
  exact ⟨(a1 hl).1, (a1 hl).2, (N78_Bax.fine_of_nice (N78_Bax.exhausts_Wd hp) (a2 hl)).1⟩

/-- The trials with two landings of gap zero, for one pair of logarithms. -/
def Tr (e : Exp) (j : Bool) (sm sh : ℂ) : Set (DirectedPair × (Ray × Ray)) := TrisL e j sm sh (fun n => Lnd (!n)) (fun n => Lnd (!n))

theorem side_pos (hs : e.side false ≠ e.side true) (i : Bool) : e.side i ≠ i ↔ (!near e j (!j)) = true := by
  unfold near
  cases i <;> cases j <;> cases h1 : e.side false <;> cases h2 : e.side true <;> simp_all

theorem tr_ray {z : DirectedPair × (Ray × Ray)} (hz : z ∈ Tr e j sm sh) (i : Bool) : (chartSeed e z.1 i, rayOf z.2 i) ∈ Lnd (!near e j (!j)) := by
  by_cases hi : i = j
  · rw [hi]; exact hz.2.2
  · rw [show i = !j by revert hi; cases i <;> cases j <;> simp]; exact hz.2.1

theorem chart_ok {x : DirectedPair} {i : Bool} (hl : ∃ l, lensProp e x i l) : ChartOK e x i :=
  ⟨hl, (Classical.epsilon_spec (p := fun l => lensProp e x i l) hl).2.1.imp fun _ hu => ⟨hu.1, hu.2.2⟩⟩

/-- **A trial in `Tr` lands, with gap zero.** -/
theorem tr_facts (hp : p.good) (hs : e.side false ≠ e.side true) {z : DirectedPair × (Ray × Ray)} (ho : SeedM.Good z.1) (hr : ROk p e z) (hz : z ∈ Tr e j sm sh) :
    (∀ i, Landed e z.1 z.2 i ∧ Idx (wanted e i) (rayOf z.2 i)) ∧ GapZero e z.1 z.2 := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hl := hz.1.2
  have key : ∀ i, Landed e z.1 z.2 i ∧ Idx (wanted e i) (rayOf z.2 i) := fun i => by
    obtain ⟨r1, r2, r3⟩ := hr i (hl i)
    have h1 := tr_ray hz i
    obtain ⟨y, y1, y2, -⟩ := (lnd_iff hk _ (E3.seed_height (hl i)) r1 r2).2 h1
    have hy : if e.side i ≠ i then 0 < y else y < 0 := by
      by_cases h : e.side i ≠ i
      · rw [ite_eq_left h]; rwa [ite_eq_left ((side_pos hs i).1 h)] at y1
      · rw [ite_eq_right h]; rwa [ite_eq_right fun h' => h ((side_pos hs i).2 h')] at y1
    have hy0 : y ≠ 0 := by
      split_ifs at hy
      · exact hy.ne'
      · exact hy.ne
    obtain ⟨b1, b2⟩ := N78_Bon.lens_ok ho (hl i)
    obtain ⟨-, c2, -⟩ := N78_Bax.aux_clock (IGBlueprint.E3.RayW.seed_mem (hl i)) (by rw [around_height (E3.seed_height (hl i))]; exact r3) hy0 y2 b1 b2
    refine ⟨⟨y, ⟨hy, y2⟩, c2⟩, ?_⟩
    have h3 := h1.2.2
    unfold wanted
    by_cases h : e.side i ≠ i
    · rw [ite_eq_left h]; dsimp only at h3; rwa [ite_eq_left ((side_pos hs i).1 h)] at h3
    · rw [ite_eq_right h]; dsimp only at h3; rwa [ite_eq_right fun h' => h ((side_pos hs i).2 h')] at h3
  exact ⟨key, (N78_Gpz.gapZero_iff' hk (fun i => chart_ok (hl i)) (fun i => (key i).1) fun i => (hr i (hl i)).1).2 fun i => (key i).2⟩

/-- **A success is in `Tr`.** -/
theorem base_tr (hp : p.good) {z : DirectedPair × (Ray × Ray)} (hr : ROk p e z) (hB : Base e z.1 z.2) (hS : Same (pr z.1 j) sm sh) : z ∈ Tr e j sm sh := by
  have hs : e.side false ≠ e.side true := hB.2.2.2.1
  obtain ⟨-, c1, c2, -, c3⟩ := (base_iff e _ _).1 hB
  have key : ∀ i, (chartSeed e z.1 i, rayOf z.2 i) ∈ Lnd (!near e j (!j)) := fun i => by
    obtain ⟨r1, r2, -⟩ := hr i (c1 i).1
    obtain ⟨y, hy, -⟩ := c2 i
    refine (lnd_iff ⟨hp.1.1, hp.1.2⟩ _ (E3.seed_height (c1 i).1) r1 r2).1 ⟨y, ?_, hy.2, c3 i y hy⟩
    have h1 := hy.1
    by_cases h : e.side i ≠ i
    · rw [ite_eq_left h] at h1; rwa [ite_eq_left ((side_pos hs i).1 h)]
    · rw [ite_eq_right h] at h1; rwa [ite_eq_right fun h' => h ((side_pos hs i).2 h')]
  exact ⟨⟨hS, fun i => (c1 i).1⟩, key _, key _⟩

/-- **The exact law.** -/
theorem law_exact (hp : p.good) (hP : OrderedResampling p P) {κ : Kernel DirectedPair (Ray × Ray)} [hκm : IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂P, κ x = (auxLaw p e x false).prod (auxLaw p e x true)) (hs : e.side false ≠ e.side true) (hz : ∀ i, e.seed i ≠ 0)
    (h1 : Complex.exp sm = e.seed (!j)) (h2 : Complex.exp sh = e.seed j) :
    NullMeasurableSet (Tr e j sm sh) (P ⊗ₘ κ) ∧ AEMeasurable (fun z : DirectedPair × (Ray × Ray) => val e j sm sh z.1 z.2) ((P ⊗ₘ κ).restrict (Tr e j sm sh)) ∧
    ∀ Φ : (Curve × (ℕ → Curve)) × Four → ℝ≥0∞, Measurable Φ →
      ∫⁻ x in {x | Same (pr x j) sm sh}, ∫⁻ h in FSet condF p j (near e j (!j)) sm sh (pr x j), Φ (rec j sm x, two p j (near e j (!j)) sm sh (pr x j) h) ∂(movingWord p j).field p.q ∂P =
        ∫⁻ z in Tr e j sm sh, Φ (val e j sm sh z.1 z.2) ∂(P ⊗ₘ κ) := by
  obtain ⟨a1, a2⟩ := lawGe condF _ _ (fun n => lnd_meas (!n)) (fun n => lnd_meas (!n)) back_condF p P hp hP e κ hκm hκ j sm sh hs hz h1 h2
  obtain ⟨-, -, b3⟩ := piece_lawB (j := j) reads_condF hp hP hκ hs hz h1 h2
  refine ⟨a1, (piece_law (j := j) hp hP hκ hs hz h1 h2).1.mono_measure (Measure.restrict_mono (fun z hz => hz.1) le_rfl), fun Φ hΦ => le_antisymm (a2 Φ hΦ) (le_trans ?_ (b3 Φ hΦ))⟩
  have hle : Tr e j sm sh ≤ᵐ[P ⊗ₘ κ] DomB e j sm sh := by
    have c1 : ∀ᵐ z ∂(P ⊗ₘ κ), SeedM.Good z.1 := by
      have := hP.1
      refine ae_of_ae_map (f := Prod.fst) (p := fun x => SeedM.Good x) measurable_fst.aemeasurable ?_
      rw [show (P ⊗ₘ κ).map Prod.fst = P from Measure.fst_compProd P κ]; exact SeedM.ae_good p P hP
    filter_upwards [c1, ae_rok hp hP hκ] with z d1 d2 hz
    exact ⟨hz.1, (tr_facts hp hs d1 d2 hz).1⟩
  exact lintegral_mono' (Measure.restrict_mono_ae hle) le_rfl

end IGBlueprint.Lib.N78_Mzp
