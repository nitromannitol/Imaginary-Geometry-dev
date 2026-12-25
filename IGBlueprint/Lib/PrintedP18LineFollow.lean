import IGBlueprint.Lib.PrintedP18Line
import IGBlueprint.Lib.PrintedP4HelperPairs
import IGBlueprint.Lib.N43_1FinCut
import IGBlueprint.Lib.N43_1Fin
import IGBlueprint.Lib.N28_2FinFine
import IGBlueprint.Lib.N27_1StoppedRead
import InteractingSLE.Spec.Supplement.GW4IdentHull
import InteractingSLE.Spec.Sec7.SideHeightGeom
import InteractingSLE.Spec.Sec7.LocalExtGChart

/-! Imaginary Geometry IV, the uniqueness in the last sentence of Theorem 1.8: the helpers of the path
theorem. If two curves from the tip are run near every later time by helper lines of the same angle
which join them from the part of the boundary left over, then, almost surely, at every pair of later
times the two helpers leave every common stretch together. This is the premise `follow` of
`path_same`. It is stated for two passages, so it serves the lines from the real line and the lines
from inside. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.P18

open IGBlueprint.Lib

/-- The curve `β` follows the passage `B` from the time `s` up to the time `t₁`: it is continuous,
and on every interval of `B` after `s` the passage is a continuous curve which does not pause and
which `β` equals up to `t₁`. -/
def Runs (B : Passage) (β : ℝ → ℂ) (s t₁ : ℝ) : Prop :=
  Continuous β ∧ ∀ a c : ℝ, s < a → a < c → c ∈ B.I → ∃ β' : ℝ → ℂ, Continuous β' ∧
    EqOn β' B.pos (Icc a c) ∧ Moves β' a c ∧ EqOn β β' (Icc a (min c t₁))

open InteractingSLE QuantumZipper in
/-- A generating trace is not constant on any interval of its lifetime. -/
theorem trace_moves {W : ℝ≥0 → ℝ} {ζ : ℝ≥0∞} {η : ℝ≥0 → ℂ}
    (hg : IsGeneratingTrace W ζ η) (hW : Continuous W) {s s' : ℝ≥0} (hss : s < s')
    (hs' : (s' : ℝ≥0∞) < ζ) : ¬ ∀ r ∈ Icc s s', η r = η s := by
  intro hc
  set V : ℝ → ℝ := fun r => W (min r.toNNReal s') with hVdef
  have hV : Continuous V := hW.comp (continuous_real_toNNReal.min continuous_const)
  set m : ℝ≥0 := (s + s') / 2 with hm
  have hsm : s < m := left_lt_add_div_two.2 hss
  have hms : m < s' := add_div_two_lt_right.2 hss
  have hHull : ∀ t : ℝ≥0, t < s' →
      fwdHull V t = fillH (η '' Icc 0 t) := by
    intro t ht
    have htz : (t : ℝ≥0∞) < ζ := (ENNReal.coe_lt_coe.2 ht).trans hs'
    rw [← InteractingSLE.Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hg htz]
    refine InteractingSLE.LocalExt.fwdHull_congr_of_eqOn_of_lt t.2 (NNReal.coe_lt_coe.2 ht)
      fun r hr => ?_
    show W (min r.toNNReal s') = W r.toNNReal
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr.2)]
  have hsame : η '' Icc 0 m = η '' Icc 0 s := by
    refine subset_antisymm ?_ (image_mono (Icc_subset_Icc_right hsm.le))
    rintro z ⟨r, hr, rfl⟩
    by_cases hrs : r ≤ s
    · exact ⟨r, ⟨hr.1, hrs⟩, rfl⟩
    · refine ⟨s, ⟨zero_le, le_rfl⟩, ?_⟩
      rw [hc r ⟨le_of_not_ge hrs, hr.2.trans hms.le⟩]
  have he : (⟨fwdHull V s, isHPHull_fwdHull hV s.2⟩ :
        HPHull) =
      ⟨fwdHull V m, isHPHull_fwdHull hV m.2⟩ := by
    apply Subtype.ext
    change fwdHull V s = fwdHull V m
    rw [hHull s hss, hHull m hms, hsame]
  have hcap := congrArg HPHull.hcap he
  have h2 : (2 : ℝ) * (s : ℝ) = 2 * (m : ℝ) :=
    (InteractingSLE.Theorem14.GW4Ident.hcap_fwdHull_eq hV s.2).symm.trans
      (hcap.trans (InteractingSLE.Theorem14.GW4Ident.hcap_fwdHull_eq hV m.2))
  have : (s : ℝ) < m := NNReal.coe_lt_coe.2 hsm
  linarith

/-- A line from the real line with a generated stage follows its passage from every time. -/
theorem stopped_runs {x : ℝ} {W : ℝ≥0 → ℝ} {Y : ℝ≥0 → ℂ} {ζ : ℝ≥0∞}
    (h : (bdryStage W Y ζ x).generated) (hW : Continuous W) (s : ℝ≥0) (t₁ : ℝ) :
    Runs (linePassage Y ζ) (fun v => Y (min (v.toNNReal : ℝ≥0∞) ζ).toNNReal) s t₁ := by
  set a := bdryStage W Y ζ x with ha
  have hη : ∀ t : ℝ≥0, a.η t = Y (min (t : ℝ≥0∞) ζ).toNNReal - x := fun _ => rfl
  have hβ : ∀ v : ℝ, Y (min (v.toNNReal : ℝ≥0∞) ζ).toNNReal = a.η v.toNNReal + x :=
    fun v => by rw [hη]; ring
  have hcont : Continuous a.η := by
    have hon : ContinuousOn a.η {t | (t : ℝ≥0∞) ≤ ζ} := h.1.2.1
    have hclamp : ∀ t : ℝ≥0, a.η t = a.η (min (t : ℝ≥0∞) ζ).toNNReal := fun t => by
      have hne : min (t : ℝ≥0∞) ζ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
      rw [hη, hη, ENNReal.coe_toNNReal hne, min_assoc, min_self]
    have hm : Continuous fun t : ℝ≥0 => (min (t : ℝ≥0∞) ζ).toNNReal := by
      rcases eq_or_ne ζ ⊤ with hz | hz
      · have e : (fun t : ℝ≥0 => (min (t : ℝ≥0∞) ζ).toNNReal) = id := by
          funext t; simp [hz]
        rw [e]; exact continuous_id
      · obtain ⟨z, rfl⟩ : ∃ z : ℝ≥0, ζ = z := ⟨ζ.toNNReal, (ENNReal.coe_toNNReal hz).symm⟩
        have e : (fun t : ℝ≥0 => (min (t : ℝ≥0∞) (z : ℝ≥0∞)).toNNReal) = fun t => min t z := by
          funext t; rw [← ENNReal.coe_min, ENNReal.toNNReal_coe]
        rw [e]; exact continuous_id.min continuous_const
    have e : a.η = a.η ∘ fun t : ℝ≥0 => (min (t : ℝ≥0∞) ζ).toNNReal := funext hclamp
    rw [e]
    refine hon.comp_continuous hm fun t => ?_
    have hne : min (t : ℝ≥0∞) ζ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
    show ((min (t : ℝ≥0∞) ζ).toNNReal : ℝ≥0∞) ≤ ζ
    rw [ENNReal.coe_toNNReal hne]
    exact min_le_right _ _
  have hβc : Continuous fun v : ℝ => Y (min (v.toNNReal : ℝ≥0∞) ζ).toNNReal := by
    simp only [hβ]
    exact (hcont.comp continuous_real_toNNReal).add continuous_const
  refine ⟨hβc, fun a₀ c hsa hac hc => ⟨_, hβc, ?_⟩⟩
  have hlt : ∀ v : ℝ, v ≤ c → (v.toNNReal : ℝ≥0∞) < ζ := fun v hv =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hv)) hc.2
  have heq : ∀ v : ℝ, v ≤ c → Y (min (v.toNNReal : ℝ≥0∞) ζ).toNNReal = Y v.toNNReal :=
    fun v hv => by rw [min_eq_left (hlt v hv).le, ENNReal.toNNReal_coe]
  refine ⟨fun v hv => heq v hv.2, fun p q hp hpq hq hconst => ?_, fun _ _ => rfl⟩
  have hp0 : 0 ≤ p := s.coe_nonneg.trans (hsa.le.trans hp)
  have hq0 : 0 ≤ q := hp0.trans hpq.le
  refine trace_moves h.1 hW ((Real.toNNReal_lt_toNNReal_iff (hp0.trans_lt hpq)).2 hpq)
    (hlt q hq) fun r hr => ?_
  have hr1 : p ≤ (r : ℝ) := by
    have := NNReal.coe_le_coe.2 hr.1; rwa [Real.coe_toNNReal p hp0] at this
  have hr2 : (r : ℝ) ≤ q := by
    have := NNReal.coe_le_coe.2 hr.2; rwa [Real.coe_toNNReal q hq0] at this
  have e : Y (min (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ζ).toNNReal
      = Y (min (p.toNNReal : ℝ≥0∞) ζ).toNNReal := hconst r ⟨hr1, hr2⟩
  rw [hβ, hβ, Real.toNNReal_coe] at e
  exact add_right_cancel e

/-- A piece which a helper has too gives a clock from the curve to any arc which is that helper. -/
theorem clock_of_piece {β : ℝ → ℂ} {B H D : Passage} {a c s u T : ℝ} (hβ : Continuous β)
    (eβ : EqOn β B.pos (Icc a c)) (mβ : Moves β a c) (ac : a < c) (su : s < u) (hD : ArcsTo D T)
    (uT : u ≤ T) (eD : EqOn D.pos H.pos (Iic T)) (hp : H.piece s u = B.piece a c) :
    ∃ φ, Clk2 β D.pos a c s u φ := by
  have h1 : B.piece a c = Curve.ofRaw (rawSeg β hβ a c) := by
    refine N17_2Chart.ofFun_eq fun x => ?_
    have hx : a + (c - a) * (x : ℝ) ∈ Icc a c :=
      ⟨by nlinarith [x.2.1], by nlinarith [x.2.2]⟩
    show pt (β (a + (c - a) * (x : ℝ))) = pt (B.pos (a + (c - a) * (x : ℝ)))
    rw [eβ hx]
  have h2 : H.piece s u = Curve.ofRaw (rawSeg D.pos hD.cont s u) := by
    refine N17_2Chart.ofFun_eq fun x => ?_
    have hx : s + (u - s) * (x : ℝ) ∈ Iic T := le_trans (by nlinarith [x.2.2]) uT
    show pt (D.pos (s + (u - s) * (x : ℝ))) = pt (H.pos (s + (u - s) * (x : ℝ)))
    rw [eD hx]
  exact clk_of_cost hβ hD.cont ac su mβ (hD.moves uT) (cost_of_eq (h1.symm.trans (hp.symm.trans h2)))

/-- A regular ray whose trace does not return to its start after `s` is followed by every
continuous curve which is its passage up to `t₁`. -/
theorem ray_runs {z : ℂ} {Y : Ray} {k θ s t₁ : ℝ} {β : ℝ → ℂ}
    (hr : N25_1Fin.Rg (.flow k 0 0) (around hWin z) Y)
    (hne : ∀ y ∈ (Passage.ray hWin z Y k θ).I, s < y → N25_6Fin.posAt (around hWin z) Y y ≠ 0)
    (hβ : Continuous β) (eβ : EqOn β (Passage.ray hWin z Y k θ).pos (Iic t₁)) :
    Runs (Passage.ray hWin z Y k θ) β s t₁ := by
  have h := N28_2Fin.walks_of_rg hr
  refine ⟨hβ, fun a c hsa hac hc => ?_⟩
  set V := around hWin z with hV
  obtain ⟨n, hn⟩ := h.level hc
  set kc := sInf {n | c ≤ Ray.endTime V Y n} with hkc
  have hkce : c ≤ Ray.endTime V Y kc :=
    Nat.sInf_mem (s := {n | c ≤ Ray.endTime V Y n}) ⟨n, hn.le⟩
  set β' : ℝ → ℂ := fun y => (Y kc).η (min c y) + z with hβ'
  have hβ'c : Continuous β' :=
    ((h.continuous_η kc).comp (continuous_const.min continuous_id)).add continuous_const
  have e : EqOn β' (Passage.ray hWin z Y k θ).pos (Icc a c) := by
    intro y hy
    have hyI : y ∈ N25_6Fin.Alive V Y := ⟨n, hy.2.trans hn.le⟩
    have h0 := hne y hyI (hsa.trans_le hy.1)
    have hrd := (h.read (hy.2.trans hkce)).2
    have hexp := h.exp_logPath hyI h0
    show (Y kc).η (min c y) + z = Complex.exp (deck 0 (Ray.logPath V Y y)) + z
    rw [min_eq_right hy.2, N29_1.exp_deck, hexp, hrd]
  refine ⟨β', hβ'c, e, fun p q _ hpq hq hconst => ?_,
    fun y hy => (eβ (hy.2.trans (min_le_right _ _))).trans
      (e ⟨hy.1, hy.2.trans (min_le_left _ _)⟩).symm⟩
  refine IGBlueprint.Lib.N27_1.StoppedRead.not_const_eta_to (h.geo kc) hpq (hq.trans hkce)
    fun x hx => ?_
  have e1 := hconst x hx
  simp only [hβ', min_eq_right (hx.2.trans hq), min_eq_right (hpq.le.trans hq)] at e1
  exact add_right_cancel e1

/-- A clock cut at an earlier right end, read by a curve which agrees there. -/
theorem clk_cut {f f' g : ℝ → ℂ} {s c b u t v : ℝ} {ψ : ℝ → ℝ} (h : Clk2 f' g s c t v ψ)
    (su : s < u) (ub : u < b) (bc : b ≤ c) (e : EqOn f f' (Icc s b)) :
    ψ b ≤ v ∧ u < b ∧ Clk2 f g s b t (ψ b) ψ := by
  have sc : s ≤ c := (su.trans ub).le.trans bc
  refine ⟨?_, ub, h.mono.mono (Icc_subset_Icc_right bc), h.cont.mono (Icc_subset_Icc_right bc),
    h.left, rfl, fun x hx => (h.pos (Icc_subset_Icc_right bc hx)).trans (e hx).symm⟩
  exact (h.mono.monotoneOn ⟨(su.trans ub).le, bc⟩ (right_mem_Icc.2 sc) bc).trans_eq h.right

variable {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- **The helpers of the path theorem**, for the lines of one angle: at every pair of times near which
the two curves are run by helpers, `HelperFollow` holds. -/
theorem helper_follow {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop} (P : Measure Ω)
    [IsProbabilityMeasure P] (S : Lines p q N Ω) (hS : S.legal Gap P) (a : Fin p ⊕ Fin q) :
    ∀ᵐ ω ∂P, ∀ (B C : Passage) (β γ : ℝ → ℂ) (Z T : Set ℂ) (s t t₁ u v : ℝ),
      Runs B β s t₁ → Runs C γ s t → Goes (S.helper a ω) Z B T s u →
      Goes (S.helper a ω) Z C T s v → u < t₁ → v < t → HelperFollow β γ t t₁ u v := by
  obtain ⟨h1, h2, -, h4, -, -, -, -, -, -, -, -, -, -, h15⟩ := hS
  obtain ⟨-, hHt, -, -⟩ := IGBlueprint.Lib.N43_1Fin.half_greenian
  have hlaw : (Background.proper hWin S.b.mean).law = S.b.law := if_neg hHt
  have hpairs : ∀ᵐ ω ∂P, ∀ n m : ℕ, ∀ r ∈ (S.helper a ω n).I, ∀ r' ∈ (S.helper a ω m).I,
      ∃ (A A' : Passage) (T T' : ℝ), r < T ∧ r' < T' ∧ ArcsTo A T ∧ ArcsTo A' T' ∧
        EqOn A.pos (S.helper a ω n).pos (Iic T) ∧ EqOn A'.pos (S.helper a ω m).pos (Iic T') ∧
        Stretched A A' T T' := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro m
    have hg : SameField (.proper hWin S.b.mean) S.k P ![S.zs n, S.zs m]
        (fun _ => Sum.elim S.φ S.θ a) S.h (fun ω => ![S.C a n ω, S.C a m ω]) := by
      refine ⟨h1, IGBlueprint.Lib.N43_1Fin.half_fits h2, inferInstance, ?_, fun i => ?_⟩
      · rw [hlaw]; exact h4
      · fin_cases i
        exacts [h15 a n, h15 a m]
    exact helper_pairs (.proper hWin S.b.mean) hHt S.k P ![S.zs n, S.zs m] (Sum.elim S.φ S.θ a)
      S.h (fun ω => ![S.C a n ω, S.C a m ω]) hg
  filter_upwards [hpairs] with ω hω B C β γ Z T s t t₁ u v rB rC gB gC ut vt
  obtain ⟨n, a₁, c₁, hsa, hau, huc, hBI, -, hj⟩ := gB
  obtain ⟨m, a₂, c₂, hsa', hav, hvc, hCI, -, hj'⟩ := gC
  obtain ⟨s₁, u₁, su₁, hI1, -, hp1⟩ := hj
  obtain ⟨s₂, u₂, su₂, hI2, -, hp2⟩ := hj'
  have ac1 : a₁ < c₁ := hau.trans huc
  have ac2 : a₂ < c₂ := hav.trans hvc
  obtain ⟨β', hβ', eβ, mβ, ββ⟩ :=
    rB.2 a₁ c₁ hsa ac1 (hBI (right_mem_Icc.2 ac1.le))
  obtain ⟨γ', hγ', eγ, mγ, γγ⟩ :=
    rC.2 a₂ c₂ hsa' ac2 (hCI (right_mem_Icc.2 ac2.le))
  obtain ⟨A, A', T₁, T₂, hr, hr', hA, hA', eA, eA', hSt⟩ :=
    hω n m u₁ (hI1 (right_mem_Icc.2 su₁.le)) u₂ (hI2 (right_mem_Icc.2 su₂.le))
  obtain ⟨φ, hφ⟩ := clock_of_piece hβ' eβ mβ ac1 su₁ hA hr.le eA hp1
  obtain ⟨χ, hχ⟩ := clock_of_piece hγ' eγ mγ ac2 su₂ hA' hr'.le eA' hp2
  obtain ⟨b₁, ub, bφ⟩ := clk_cut hφ hau (lt_min huc ut) (min_le_left c₁ t₁) ββ
  obtain ⟨b₂, vb, bχ⟩ := clk_cut hχ hav (lt_min hvc vt) (min_le_left c₂ t) γγ
  exact ⟨A, A', 0, a₁, min c₁ t₁, a₂, min c₂ t, T₁, T₂, φ, χ, s₁, φ (min c₁ t₁), s₂,
    χ (min c₂ t), β, γ, hA, hA', hau, ub, hav, vb, rB.1, rC.1, bφ, bχ,
    fun y _ => (add_zero _).symm, fun y _ => (add_zero _).symm, b₁.trans_lt hr, b₂.trans_lt hr',
    hSt⟩

/-- **The premise `follow` of `path_same` for a line from the real line** and a flow line of the
conditional field from its tip. -/
theorem line_follow {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop} (P : Measure Ω)
    [IsProbabilityMeasure P] (S : Lines p q N Ω) (hS : S.legal Gap P) (i : Fin p)
    (h' : Ω → HField) (W : Ω → ℝ≥0 → ℝ) :
    ∀ᵐ ω ∂P, ∀ (s t t₁ : ℝ≥0) (W' : ℝ≥0 → ℝ) (Y : ℝ≥0 → ℂ) (ζ' : ℝ≥0∞),
      S.lineFrom i h' W ω s (W ω) (S.η i ω) (S.ζ i ω) t₁ → S.lineFrom i h' W ω s W' Y ζ' t →
      let β : ℝ → ℂ := fun v => S.η i ω (min (v.toNNReal : ℝ≥0∞) (S.ζ i ω)).toNNReal
      let γ : ℝ → ℂ := fun v => Y (min (v.toNNReal : ℝ≥0∞) ζ').toNNReal
      ∀ (u v : ℝ) (ψ : ℝ → ℝ), (s : ℝ) < u → u < t₁ → (s : ℝ) < v → v < t →
        Clk2 β γ s u s v ψ → HelperFollow β γ t t₁ u v := by
  filter_upwards [helper_follow P S hS (.inl i)] with ω hω s t t₁ W' Y ζ' hB hY
  intro β γ u v ψ hsu hut hsv hvt _
  exact hω _ _ β γ _ _ (s : ℝ) (t : ℝ) (t₁ : ℝ) u v
    (stopped_runs hB.regular.2.2 hB.regular.1 s _) (stopped_runs hY.regular.2.2 hY.regular.1 s _)
    (hB.goes u hsu hut) (hY.goes v hsv hvt) hut hvt

/-- **The premise `follow` of `path_same` for two flow lines from inside**, whose traces do not return
to their starts after `s`. -/
theorem ray_follow {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop} (P : Measure Ω)
    [IsProbabilityMeasure P] (S : Lines p q N Ω) (hS : S.legal Gap P) (a : Fin p ⊕ Fin q) :
    ∀ᵐ ω ∂P, ∀ (z z' : ℂ) (Y Y' : Ray) (k k' θ θ' : ℝ) (Z T : Set ℂ) (β γ : ℝ → ℂ) (s t t₁ : ℝ),
      N25_1Fin.Rg (.flow k 0 0) (around hWin z) Y →
      N25_1Fin.Rg (.flow k' 0 0) (around hWin z') Y' →
      (∀ y ∈ (Passage.ray hWin z Y k θ).I, s < y → N25_6Fin.posAt (around hWin z) Y y ≠ 0) →
      (∀ y ∈ (Passage.ray hWin z' Y' k' θ').I, s < y →
        N25_6Fin.posAt (around hWin z') Y' y ≠ 0) →
      Continuous β → Continuous γ → EqOn β (Passage.ray hWin z Y k θ).pos (Iic t₁) →
      EqOn γ (Passage.ray hWin z' Y' k' θ').pos (Iic t) →
      ∀ u v, Goes (S.helper a ω) Z (Passage.ray hWin z Y k θ) T s u →
        Goes (S.helper a ω) Z (Passage.ray hWin z' Y' k' θ') T s v → u < t₁ → v < t →
        HelperFollow β γ t t₁ u v := by
  filter_upwards [helper_follow P S hS a] with ω hω z z' Y Y' k k' θ θ' Z T β γ s t t₁ hr hr' hne
    hne' hβ hγ eβ eγ u v g g' ut vt
  exact hω _ _ β γ Z T s t t₁ u v (ray_runs hr hne hβ eβ) (ray_runs hr' hne' hγ eγ) g g' ut vt

end IGBlueprint.PrintedIV.P18
