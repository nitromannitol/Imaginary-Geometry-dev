import IGBlueprint.QScratch.HeldMean
import IGBlueprint.Lib.N29_5FinOrd
import IGBlueprint.Lib.N29_5FinCell
import IGBlueprint.Lib.N29_5FinBank
import IGBlueprint.Lib.N33_1FinDsk
import IGBlueprint.Lib.N59_2FinBase
import IGBlueprint.Lib.N77_4DeformSqueeze
import IGBlueprint.Lib.N77_4DeformCurve

/-! Node 78.1, the branch of the argument of a chamber chart (words: HeldMean). One leaf of the uniqueness of `ChartTurn`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.E3

variable (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool) (hA : HeldPath I A second)
  (D : Chamber) (hD : D ∈ I.disks A second)
include hI hA hD

theorem side_lower (E : Curve) (hE : E = (I.pieces A second).1 ∨ E = (I.pieces A second).2) (x : ℝ)
    (hx : 0 < x) (harc : ∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ E.trace) : E = (I.pieces A second).1 := by
  open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin in
  · rcases hE with h | h
    · exact h
    exfalso
    subst h
    -- A gap between two ordered lines which differ only in a closed half plane lies in its interior.
    have G_le : ∀ (p q : ℝ → ℂ) (c : ℝ), ProperLine p → ProperLine q → Below p q →
        (∀ t, p t ∉ range q → (p t).re ≤ c) → (∀ t, q t ∉ range p → (q t).re ≤ c) →
        ∀ z ∈ Gap p q, z.re < c := by
      intro p q c hp hq hpq hP hQ z hz
      by_contra hzc
      rw [not_lt] at hzc
      obtain ⟨s₀, s₁, t₀, t₁, hC, hin, -⟩ := exists_cell hp hq hpq hz
      have rev : ∀ s s' u u' : ℝ, s ∈ Icc (0 : ℝ) 1 → s' ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 →
          u' ∈ Icc (0 : ℝ) 1 → lineArc p s = lineArc q s' → lineArc p u = lineArc q u' → s' < u' →
          s < u := by
        intro s s' u u' hs hs' hu hu' e1 e2 hlt
        by_contra hn
        rw [not_lt] at hn
        rcases hn.lt_or_eq with h | h
        · exact lt_asymm hlt (contact_lt hp hq hpq hu hu' hs hs' e2 e1 h)
        · subst h
          exact (ne_of_lt hlt) (lineArc_injOn hq hs' hu' (e1.symm.trans e2))
      set K : Set ℂ := {w : ℂ | w.re ≤ squeeze c} with hK
      have Kc : IsClosed K := isClosed_le Complex.continuous_re continuous_const
      have wallP : ∀ s ∈ Ioo s₀ s₁, lineArc p s ∈ K := by
        intro s hs
        have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hC.s0 hs.1, lt_of_lt_of_le hs.2 hC.s1⟩
        show (lineArc p s).re ≤ squeeze c
        rw [lineArc_mid hs', pk_re]
        refine strictMono_squeeze.monotone (hP _ ?_)
        rintro ⟨t, ht⟩
        obtain ⟨σ, hσ, hσe⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt t
        exact hC.free s hs σ (Ioo_subset_Icc_self hσ) (by rw [lineArc_mid hs', lineArc_mid hσ, hσe, ht])
      have wallQ : ∀ t ∈ Ioo t₀ t₁, lineArc q t ∈ K := by
        intro t ht
        have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hC.t0 ht.1, lt_of_lt_of_le ht.2 hC.t1⟩
        show (lineArc q t).re ≤ squeeze c
        rw [lineArc_mid ht', pk_re]
        refine strictMono_squeeze.monotone (hQ _ ?_)
        rintro ⟨σ', hσ'⟩
        obtain ⟨σ, hσ, hσe⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt σ'
        have e : lineArc p σ = lineArc q t := by rw [lineArc_mid hσ, lineArc_mid ht', hσe, hσ']
        have l1 := rev s₀ t₀ σ t hC.s0I hC.t0I (Ioo_subset_Icc_self hσ) (Ioo_subset_Icc_self ht')
          hC.opening e ht.1
        have l2 := rev σ t s₁ t₁ (Ioo_subset_Icc_self hσ) (Ioo_subset_Icc_self ht') hC.s1I hC.t1I
          e hC.closing ht.2
        exact hC.free σ ⟨l1, l2⟩ t (Ioo_subset_Icc_self ht') e
      have clP : lineArc p '' Icc s₀ s₁ ⊆ K := by
        have hcl : lineArc p '' closure (Ioo s₀ s₁) ⊆ closure (lineArc p '' Ioo s₀ s₁) :=
          ContinuousOn.image_closure (by
            rw [closure_Ioo hC.slt.ne]; exact (lineArc_continuousOn hp).mono hC.sIcc)
        rw [closure_Ioo hC.slt.ne] at hcl
        exact hcl.trans (closure_minimal (by rintro _ ⟨s, hs, rfl⟩; exact wallP s hs) Kc)
      have clQ : lineArc q '' Icc t₀ t₁ ⊆ K := by
        have hcl : lineArc q '' closure (Ioo t₀ t₁) ⊆ closure (lineArc q '' Ioo t₀ t₁) :=
          ContinuousOn.image_closure (by
            rw [closure_Ioo hC.tlt.ne]; exact (lineArc_continuousOn hq).mono hC.tIcc)
        rw [closure_Ioo hC.tlt.ne] at hcl
        exact hcl.trans (closure_minimal (by rintro _ ⟨s, hs, rfl⟩; exact wallQ s hs) Kc)
      have loopK : loop p q s₀ s₁ t₀ t₁ ⊆ K := union_subset clP clQ
      set V : Set ℂ := {w : ℂ | squeeze c < w.re} with hV
      have Vc : IsPreconnected V := (convex_halfSpace_re_gt (squeeze c)).isPreconnected
      have Vu : ¬ Bornology.IsBounded V := by
        intro hb
        obtain ⟨r, hr⟩ := hb.subset_closedBall 0
        have hm : ((|squeeze c| + |r| + 1 : ℝ) : ℂ) ∈ V := by
          show squeeze c < ((|squeeze c| + |r| + 1 : ℝ) : ℂ).re
          rw [Complex.ofReal_re]
          linarith [le_abs_self (squeeze c), abs_nonneg r]
        have := hr hm
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)] at this
        linarith [le_abs_self r, abs_nonneg (squeeze c)]
      have dj : Disjoint V (loop p q s₀ s₁ t₀ t₁) :=
        Set.disjoint_left.2 fun w hw hl =>
          (not_le.2 (show squeeze c < w.re from hw)) (show w.re ≤ squeeze c from loopK hl)
      have hcl : pk z ∈ closure V := by
        rw [hV, Complex.closure_setOfPred_lt_re]
        show squeeze c ≤ (pk z).re
        rw [pk_re]
        exact strictMono_squeeze.monotone hzc
      have hJ := hC.jordan hp hq
      obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 hcl _ (InteractingSLE.WangWu.isOpen_jordanIn hJ) hin
      rcases InteractingSLE.WangWu.IsPreconnected.subset_jordanIn_or_subset_jordanOut hJ Vc
          dj with h | h
      · exact Vu ((InteractingSLE.WangWu.isBounded_jordanIn hJ).subset h)
      · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) y1 (h y2)
    have G_ge : ∀ (p q : ℝ → ℂ) (c : ℝ), ProperLine p → ProperLine q → Below p q →
        (∀ t, p t ∉ range q → c ≤ (p t).re) → (∀ t, q t ∉ range p → c ≤ (q t).re) →
        ∀ z ∈ Gap p q, c < z.re := by
      intro p q c hp hq hpq hP hQ z hz
      by_contra hzc
      rw [not_lt] at hzc
      obtain ⟨s₀, s₁, t₀, t₁, hC, hin, -⟩ := exists_cell hp hq hpq hz
      have rev : ∀ s s' u u' : ℝ, s ∈ Icc (0 : ℝ) 1 → s' ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 →
          u' ∈ Icc (0 : ℝ) 1 → lineArc p s = lineArc q s' → lineArc p u = lineArc q u' → s' < u' →
          s < u := by
        intro s s' u u' hs hs' hu hu' e1 e2 hlt
        by_contra hn
        rw [not_lt] at hn
        rcases hn.lt_or_eq with h | h
        · exact lt_asymm hlt (contact_lt hp hq hpq hu hu' hs hs' e2 e1 h)
        · subst h
          exact (ne_of_lt hlt) (lineArc_injOn hq hs' hu' (e1.symm.trans e2))
      set K : Set ℂ := {w : ℂ | squeeze c ≤ w.re} with hK
      have Kc : IsClosed K := isClosed_le continuous_const Complex.continuous_re
      have wallP : ∀ s ∈ Ioo s₀ s₁, lineArc p s ∈ K := by
        intro s hs
        have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hC.s0 hs.1, lt_of_lt_of_le hs.2 hC.s1⟩
        show squeeze c ≤ (lineArc p s).re
        rw [lineArc_mid hs', pk_re]
        refine strictMono_squeeze.monotone (hP _ ?_)
        rintro ⟨t, ht⟩
        obtain ⟨σ, hσ, hσe⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt t
        exact hC.free s hs σ (Ioo_subset_Icc_self hσ) (by rw [lineArc_mid hs', lineArc_mid hσ, hσe, ht])
      have wallQ : ∀ t ∈ Ioo t₀ t₁, lineArc q t ∈ K := by
        intro t ht
        have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hC.t0 ht.1, lt_of_lt_of_le ht.2 hC.t1⟩
        show squeeze c ≤ (lineArc q t).re
        rw [lineArc_mid ht', pk_re]
        refine strictMono_squeeze.monotone (hQ _ ?_)
        rintro ⟨σ', hσ'⟩
        obtain ⟨σ, hσ, hσe⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt σ'
        have e : lineArc p σ = lineArc q t := by rw [lineArc_mid hσ, lineArc_mid ht', hσe, hσ']
        have l1 := rev s₀ t₀ σ t hC.s0I hC.t0I (Ioo_subset_Icc_self hσ) (Ioo_subset_Icc_self ht')
          hC.opening e ht.1
        have l2 := rev σ t s₁ t₁ (Ioo_subset_Icc_self hσ) (Ioo_subset_Icc_self ht') hC.s1I hC.t1I
          e hC.closing ht.2
        exact hC.free σ ⟨l1, l2⟩ t (Ioo_subset_Icc_self ht') e
      have clP : lineArc p '' Icc s₀ s₁ ⊆ K := by
        have hcl : lineArc p '' closure (Ioo s₀ s₁) ⊆ closure (lineArc p '' Ioo s₀ s₁) :=
          ContinuousOn.image_closure (by
            rw [closure_Ioo hC.slt.ne]; exact (lineArc_continuousOn hp).mono hC.sIcc)
        rw [closure_Ioo hC.slt.ne] at hcl
        exact hcl.trans (closure_minimal (by rintro _ ⟨s, hs, rfl⟩; exact wallP s hs) Kc)
      have clQ : lineArc q '' Icc t₀ t₁ ⊆ K := by
        have hcl : lineArc q '' closure (Ioo t₀ t₁) ⊆ closure (lineArc q '' Ioo t₀ t₁) :=
          ContinuousOn.image_closure (by
            rw [closure_Ioo hC.tlt.ne]; exact (lineArc_continuousOn hq).mono hC.tIcc)
        rw [closure_Ioo hC.tlt.ne] at hcl
        exact hcl.trans (closure_minimal (by rintro _ ⟨s, hs, rfl⟩; exact wallQ s hs) Kc)
      have loopK : loop p q s₀ s₁ t₀ t₁ ⊆ K := union_subset clP clQ
      set V : Set ℂ := {w : ℂ | w.re < squeeze c} with hV
      have Vc : IsPreconnected V := (convex_halfSpace_re_lt (squeeze c)).isPreconnected
      have Vu : ¬ Bornology.IsBounded V := by
        intro hb
        obtain ⟨r, hr⟩ := hb.subset_closedBall 0
        have hm : ((-(|squeeze c| + |r| + 1) : ℝ) : ℂ) ∈ V := by
          show ((-(|squeeze c| + |r| + 1) : ℝ) : ℂ).re < squeeze c
          rw [Complex.ofReal_re]
          linarith [neg_abs_le (squeeze c), abs_nonneg r]
        have := hr hm
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_pos (by positivity)] at this
        linarith [le_abs_self r, abs_nonneg (squeeze c)]
      have dj : Disjoint V (loop p q s₀ s₁ t₀ t₁) :=
        Set.disjoint_left.2 fun w hw hl =>
          (not_le.2 (show w.re < squeeze c from hw)) (show squeeze c ≤ w.re from loopK hl)
      have hcl : pk z ∈ closure V := by
        rw [hV, Complex.closure_setOfPred_re_lt]
        show (pk z).re ≤ squeeze c
        rw [pk_re]
        exact strictMono_squeeze.monotone hzc
      have hJ := hC.jordan hp hq
      obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 hcl _ (InteractingSLE.WangWu.isOpen_jordanIn hJ) hin
      rcases InteractingSLE.WangWu.IsPreconnected.subset_jordanIn_or_subset_jordanOut hJ Vc
          dj with h | h
      · exact Vu ((InteractingSLE.WangWu.isBounded_jordanIn hJ).subset h)
      · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) y1 (h y2)
    -- The orientation of the chart: its positive half line runs along the lower wall.
    have R : ∀ f g : ℝ → ℂ, ProperLine f → ProperLine g → Below f g →
        (∀ z0 : ℂ, pt z0 ∈ D.U → z0 ∈ Gap f g ∧ connectedComponentIn (Gap f g) z0 = pt ⁻¹' D.U) →
        pole ∉ closure D.U →
        (∃ s s' : ℝ, s < s' ∧ D.enter = pt (f s) ∧ D.leave = pt (f s')) →
        D.enter ∈ pt '' range g → D.leave ∈ pt '' range g →
        ∀ ξ : ℝ, 0 < ξ → ∀ w : ℂ, D.chart (realPt ξ) = pt w → w ∉ range g := by
      intro f g hf hg hfg hc hp he hen hlv ξ hξ w hw hwg
      have hSC : StripChart D.chart D.U D.enter D.leave := Classical.epsilon_spec hD.2.1
      have hb : BijOn D.chart half D.U := hSC.1.1.1.2.2.1
      have hcc : ContinuousOn D.chart (closure half) := hSC.1.1.2
      have hci : InjOn D.chart (closure half) := hSC.2
      have hdif := hSC.1.1.1.2.2.2.2
      have hUc : IsConnected D.U := hSC.1.1.1.2.1.2
      have h0 : D.chart (pt 0) = D.enter := hSC.1.2.1
      have hpo : D.chart pole = D.leave := hSC.1.2.2
      have hI' : (0 : ℝ) < Complex.I.im := by simp
      have hIH : Complex.I ∈ IGBlueprint.H := hI'
      have vpt : ∀ z : ℂ, value (pt z) = z := fun _ => rfl
      have hsI : star Complex.I = -Complex.I := by simp
      -- Two contacts of the walls, ordered along the upper wall, are ordered along the lower wall.
      have rev : ∀ s s' u u' : ℝ, s ∈ Icc (0 : ℝ) 1 → s' ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 →
          u' ∈ Icc (0 : ℝ) 1 → lineArc f s = lineArc g s' → lineArc f u = lineArc g u' → s' < u' →
          s < u := by
        intro s s' u u' hs hs' hu hu' e1 e2 hlt
        by_contra hn
        rw [not_lt] at hn
        rcases hn.lt_or_eq with h | h
        · exact lt_asymm hlt (contact_lt hf hg hfg hu hu' hs hs' e2 e1 h)
        · subst h
          exact (ne_of_lt hlt) (lineArc_injOn hg hs' hu' (e1.symm.trans e2))
      -- Points of the closure of the region are finite.
      have ptv : ∀ q ∈ closure D.U, pt (value q) = q := by
        intro q hq
        induction q using OnePoint.rec with
        | infty => exact absurd hq hp
        | coe z => rfl
      -- The Cayley map from the closed unit disk to the closed upper half plane.
      obtain ⟨e, he_def⟩ : ∃ e : ℂ → Sph, e = fun z => diskToHalf Complex.I (pt z) := ⟨_, rfl⟩
      have e_pt : ∀ z : ℂ, z ≠ 1 → e z = pt (IGBlueprint.Lib.N33_1Fin.dh Complex.I z) := by
        intro z hz
        rw [he_def]
        exact IGBlueprint.Lib.N33_1Fin.diskToHalf_pt hz
      have e_one : e 1 = pole := by
        rw [he_def]
        simp [diskToHalf, pt]
      have e_cont : Continuous e := by
        rw [he_def]
        exact (IGBlueprint.Lib.N59_2Fin.continuous_diskToHalf _ hIH).comp OnePoint.continuous_coe
      have e_inj : InjOn e (Metric.closedBall (0 : ℂ) 1) := by
        intro a _ b _ h
        by_cases h1 : a = 1 <;> by_cases h2 : b = 1
        · rw [h1, h2]
        · rw [e_pt b h2, h1, e_one] at h
          simp [pt, pole] at h
        · rw [e_pt a h1, h2, e_one] at h
          simp [pt, pole] at h
        · rw [e_pt a h1, e_pt b h2] at h
          have h3 := OnePoint.coe_injective h
          rw [← IGBlueprint.Lib.N33_1Fin.hd_dh hIH (sub_ne_zero.2 (Ne.symm h1)), h3,
            IGBlueprint.Lib.N33_1Fin.hd_dh hIH (sub_ne_zero.2 (Ne.symm h2))]
      have e_img : e '' Metric.ball (0 : ℂ) 1 = half := by
        rw [he_def]
        apply Subset.antisymm
        · rintro _ ⟨z, hz, rfl⟩
          have z1 : z ≠ 1 := fun h => IGBlueprint.Lib.N33_1Fin.one_sub_ne hz (by rw [h, sub_self])
          exact ⟨_, IGBlueprint.Lib.N33_1Fin.dh_mem hIH hz,
            (IGBlueprint.Lib.N33_1Fin.diskToHalf_pt z1).symm⟩
        · rintro _ ⟨y, hy, rfl⟩
          have y0 : 0 < y.im := hy
          have ne : y - star Complex.I ≠ 0 := fun h => by
            have := congrArg Complex.im h
            simp at this
            linarith
          set z := IGBlueprint.Lib.N33_1Fin.hd Complex.I y with hz
          have e : IGBlueprint.Lib.N33_1Fin.dh Complex.I z = y := IGBlueprint.Lib.N33_1Fin.dh_hd hIH ne
          have z1 : z ≠ 1 := by
            intro h
            rw [h] at e
            unfold IGBlueprint.Lib.N33_1Fin.dh at e
            rw [sub_self, div_zero] at e
            rw [← e] at y0
            simp at y0
          have im := IGBlueprint.Lib.N33_1Fin.dh_im (u := Complex.I) (z := z)
          rw [e, Complex.I_im, one_mul] at im
          rw [im] at y0
          have pos : 0 < 1 - Complex.normSq z := by
            by_contra hn
            exact absurd y0
              (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (Complex.normSq_nonneg _)))
          refine ⟨z, ?_, ?_⟩
          · rw [mem_ball_zero_iff]
            rw [Complex.normSq_eq_norm_sq] at pos
            nlinarith [norm_nonneg z]
          · show diskToHalf Complex.I (pt z) = pt y
            rw [IGBlueprint.Lib.N33_1Fin.diskToHalf_pt z1, e]
      have e_mem : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, e z ∈ closure half := by
        intro z hz
        rw [← closure_ball (0 : ℂ) one_ne_zero] at hz
        have := image_closure_subset_closure_image e_cont (mem_image_of_mem e hz)
        rwa [e_img] at this
      -- The chart composed with the Cayley map, read in the plane.
      have hsub : D.chart '' closure half ⊆ closure D.U := by
        rw [← hb.image_eq]
        exact hcc.image_closure
      have k_mem : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, D.chart (e z) ∈ closure D.U :=
        fun z hz => hsub (mem_image_of_mem _ (e_mem z hz))
      have k_cont : ContinuousOn (D.chart ∘ e) (Metric.closedBall (0 : ℂ) 1) :=
        hcc.comp e_cont.continuousOn e_mem
      have v_cont : ContinuousOn (fun z => value (D.chart (e z))) (Metric.closedBall (0 : ℂ) 1) :=
        (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2
          (k_cont.congr fun z hz => ptv _ (k_mem z hz))
      obtain ⟨φ, hφd⟩ : ∃ φ : ℂ → ℂ, φ = fun z => pk (value (D.chart (e z))) := ⟨_, rfl⟩
      have hφz : ∀ z, φ z = pk (value (D.chart (e z))) := fun z => by rw [hφd]
      have valU : value '' D.U = pt ⁻¹' D.U := by
        ext z
        constructor
        · rintro ⟨q, hq, rfl⟩
          show pt (value q) ∈ D.U
          rw [ptv q (subset_closure hq)]
          exact hq
        · intro hz
          exact ⟨pt z, hz, rfl⟩
      -- The cell of the gap which is the region.
      obtain ⟨q0, hq0⟩ := hUc.nonempty
      have hq0' : pt (value q0) ∈ D.U := by rw [ptv q0 (subset_closure hq0)]; exact hq0
      obtain ⟨hz0g, hz0c⟩ := hc _ hq0'
      obtain ⟨s₀, s₁, t₀, t₁, hC, hin, hturn⟩ := exists_cell hf hg hfg hz0g
      have hU0 : pt ⁻¹' D.U = pk ⁻¹' InteractingSLE.WangWu.jordanIn (loop f g s₀ s₁ t₀ t₁) :=
        hz0c.symm.trans (hC.comp_eq hf hg hfg hin)
      have hJsub : InteractingSLE.WangWu.jordanIn (loop f g s₀ s₁ t₀ t₁) ⊆ range pk := by
        rw [range_pk]
        exact hC.inside_Diam
      have hJ := hC.jordan hf hg
      -- The composed map is a disk map of the cell.
      have hball : φ '' Metric.ball (0 : ℂ) 1 =
          InteractingSLE.WangWu.jordanIn (loop f g s₀ s₁ t₀ t₁) := by
        have : φ '' Metric.ball (0 : ℂ) 1 =
            pk '' (value '' (D.chart '' (e '' Metric.ball (0 : ℂ) 1))) := by
          rw [hφd]
          simp only [image_image]
        rw [this, e_img, hb.image_eq, valU, hU0, image_preimage_eq_of_subset hJsub]
      have hinj : InjOn φ (Metric.closedBall (0 : ℂ) 1) := by
        intro a ha b hb' hab
        rw [hφz, hφz] at hab
        have h1 := pk_injective hab
        have h2 : D.chart (e a) = D.chart (e b) :=
          calc D.chart (e a) = pt (value (D.chart (e a))) := (ptv _ (k_mem a ha)).symm
            _ = pt (value (D.chart (e b))) := by rw [h1]
            _ = D.chart (e b) := ptv _ (k_mem b hb')
        exact e_inj ha hb' (hci (e_mem a ha) (e_mem b hb') h2)
      have hφcont : ContinuousOn φ (Metric.closedBall (0 : ℂ) 1) := by
        rw [hφd]
        exact continuous_pk.comp_continuousOn v_cont
      have hcb : φ '' Metric.closedBall (0 : ℂ) 1 =
          closure (InteractingSLE.WangWu.jordanIn (loop f g s₀ s₁ t₀ t₁)) := by
        apply Subset.antisymm
        · rw [← closure_ball (0 : ℂ) one_ne_zero, ← hball]
          exact ContinuousOn.image_closure (by rw [closure_ball (0 : ℂ) one_ne_zero]; exact hφcont)
        · rw [← hball]
          exact closure_minimal (image_mono Metric.ball_subset_closedBall)
            ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hφcont).isClosed
      have hsph : φ '' Metric.sphere (0 : ℂ) 1 = loop f g s₀ s₁ t₀ t₁ := by
        rw [← Metric.closedBall_sdiff_ball, hinj.image_sdiff_subset Metric.ball_subset_closedBall, hcb,
          hball, InteractingSLE.WangWu.closure_jordanIn hJ]
        ext q
        constructor
        · rintro ⟨hq1 | hq1, hq2⟩
          · exact absurd hq1 hq2
          · exact hq1
        · intro hq
          exact ⟨Or.inr hq, fun h' => h'.1 hq⟩
      have hdiff : DifferentiableOn ℂ (unpk ∘ φ) (Metric.ball (0 : ℂ) 1) := by
        intro z hz
        have key : ∀ y ∈ Metric.ball (0 : ℂ) 1, (unpk ∘ φ) y =
            (localCoord D.chart ∘ IGBlueprint.Lib.N33_1Fin.dh Complex.I) y := by
          intro y hy
          have hy1 : y ≠ 1 := fun h => IGBlueprint.Lib.N33_1Fin.one_sub_ne hy (by rw [h, sub_self])
          show unpk (φ y) = value (D.chart (pt (IGBlueprint.Lib.N33_1Fin.dh Complex.I y)))
          rw [hφz, unpk_pk, e_pt y hy1]
        have hd1 : DifferentiableAt ℂ (IGBlueprint.Lib.N33_1Fin.dh Complex.I) z := by
          show DifferentiableAt ℂ (fun y : ℂ => (Complex.I - y * star Complex.I) / (1 - y)) z
          exact DifferentiableAt.div (by fun_prop) (by fun_prop)
            (IGBlueprint.Lib.N33_1Fin.one_sub_ne hz)
        have hmem : pt (IGBlueprint.Lib.N33_1Fin.dh Complex.I z) ∈ half :=
          ⟨_, IGBlueprint.Lib.N33_1Fin.dh_mem hIH hz, rfl⟩
        have hnp : D.chart (pt (IGBlueprint.Lib.N33_1Fin.dh Complex.I z)) ≠ pole := by
          intro h
          apply hp
          rw [← h]
          exact subset_closure (hb.mapsTo hmem)
        have hd2 := (hdif _ hmem hnp).comp z hd1
        exact hd2.differentiableWithinAt.congr key (key z hz)
      have hφ : DiskMap (InteractingSLE.WangWu.jordanIn (loop f g s₀ s₁ t₀ t₁))
          (loop f g s₀ s₁ t₀ t₁) φ := ⟨hφcont, hinj, hball, hsph, hdiff⟩
      obtain ⟨v, a, hv1, hva, hvv, hpos, -⟩ := hC.exists_banks hf hg hφ hin hturn
      -- The marked points of the chart are the two ends of the cell, in this order.
      obtain ⟨s, s', hss, hes, hls⟩ := he
      obtain ⟨_, ⟨r, rfl⟩, hr⟩ := hen
      obtain ⟨_, ⟨r', rfl⟩, hr'⟩ := hlv
      have fr : f s = g r := OnePoint.coe_injective (hes.symm.trans hr.symm)
      have fr' : f s' = g r' := OnePoint.coe_injective (hls.symm.trans hr'.symm)
      obtain ⟨σ, hσ, hσe⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt s
      obtain ⟨σ', hσ', hσe'⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt s'
      obtain ⟨τ, hτ, hτe⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt r
      obtain ⟨τ', hτ', hτe'⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt r'
      have c1 : lineArc f σ = lineArc g τ := by rw [lineArc_mid hσ, lineArc_mid hτ, hσe, hτe, fr]
      have c2 : lineArc f σ' = lineArc g τ' := by
        rw [lineArc_mid hσ', lineArc_mid hτ', hσe', hτe', fr']
      have hσσ : σ < σ' := (lt_strictMono.lt_iff_lt hσ hσ').1 (by rw [hσe, hσe']; exact hss)
      have endp : ∀ σ₁ ∈ Ioo (0 : ℝ) 1, ∀ τ₁ ∈ Icc (0 : ℝ) 1, lineArc f σ₁ = lineArc g τ₁ →
          lineArc f σ₁ ∈ loop f g s₀ s₁ t₀ t₁ → σ₁ = s₀ ∨ σ₁ = s₁ := by
        intro σ₁ hσ₁ τ₁ hτ₁ hc1 hl
        have hσI := Ioo_subset_Icc_self hσ₁
        rcases hl with ⟨u, hu, hue⟩ | ⟨u, hu, hue⟩
        · have hu' : u = σ₁ := lineArc_injOn hf (hC.sIcc hu) hσI hue
          rcases hu.1.eq_or_lt with h | h
          · exact Or.inl (by rw [← hu']; exact h.symm)
          rcases hu.2.eq_or_lt with h' | h'
          · exact Or.inr (by rw [← hu']; exact h')
          · exact absurd hc1 (hC.free σ₁ (by rw [← hu']; exact ⟨h, h'⟩) τ₁ hτ₁)
        · rcases hu.1.eq_or_lt with h | h
          · exact Or.inl (lineArc_injOn hf hσI hC.s0I (by rw [← hue, ← h, ← hC.opening]))
          rcases hu.2.eq_or_lt with h' | h'
          · exact Or.inr (lineArc_injOn hf hσI hC.s1I (by rw [← hue, h', ← hC.closing]))
          · have l1 := rev s₀ t₀ σ₁ u hC.s0I hC.t0I hσI (hC.tIcc hu) hC.opening hue.symm h
            have l2 := rev σ₁ u s₁ t₁ hσI (hC.tIcc hu) hC.s1I hC.t1I hue.symm hC.closing h'
            exact absurd hue.symm (hC.free σ₁ ⟨l1, l2⟩ u (hC.tIcc hu))
      have dm1 : IGBlueprint.Lib.N33_1Fin.dh Complex.I (-1) = 0 := by
        unfold IGBlueprint.Lib.N33_1Fin.dh
        rw [hsI]
        ring
      have φm1 : φ (-1) = lineArc f σ := by
        rw [hφz, e_pt (-1) (by norm_num), dm1, h0, hes, vpt, lineArc_mid hσ, hσe]
      have φ1 : φ 1 = lineArc f σ' := by
        rw [hφz, e_one, hpo, hls, vpt, lineArc_mid hσ', hσe']
      have m1 : φ (-1) ∈ loop f g s₀ s₁ t₀ t₁ := by
        rw [← hsph]
        exact mem_image_of_mem φ (by simp)
      have m2 : φ 1 ∈ loop f g s₀ s₁ t₀ t₁ := by
        rw [← hsph]
        exact mem_image_of_mem φ (by simp)
      rw [φm1] at m1
      rw [φ1] at m2
      have k1 := endp σ hσ τ (Ioo_subset_Icc_self hτ) c1 m1
      have k2 := endp σ' hσ' τ' (Ioo_subset_Icc_self hτ') c2 m2
      have hs01 := hC.slt
      have es0 : σ = s₀ := by
        rcases k1 with h | h
        · exact h
        · rcases k2 with h' | h' <;> linarith
      have es1 : σ' = s₁ := by
        rcases k2 with h' | h'
        · rcases k1 with h | h <;> linarith
        · exact h'
      -- Hence the Cayley coordinate of the cell is the chart itself.
      have hv : v = 1 := hinj (by simp [hv1]) (by simp) (by rw [hvv, φ1, es1])
      subst hv
      have hcm : QuantumZipper.CA.cayley (a : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 :=
        QuantumZipper.CA.cayley_mem_closedBall (by show (0 : ℝ) ≤ ((a : ℂ)).im; simp)
      have hca : (1 : ℂ) * QuantumZipper.CA.cayley (a : ℂ) = -1 :=
        hinj (by rwa [one_mul]) (by simp) (by rw [hva, φm1, es0])
      rw [one_mul] at hca
      have ha0 : (a : ℂ) = 0 := by
        rw [← QuantumZipper.CA.cayleyInv_cayley
          (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (z := (a : ℂ)) (by simp)), hca]
        unfold QuantumZipper.CA.cayleyInv
        ring
      -- The positive half line goes to the open lower wall, which the upper line does not meet.
      have hdc : ∀ y : ℂ, IGBlueprint.Lib.N33_1Fin.dh Complex.I y = QuantumZipper.CA.cayleyInv y := by
        intro y
        unfold IGBlueprint.Lib.N33_1Fin.dh QuantumZipper.CA.cayleyInv
        rw [hsI]
        ring
      have hξI : (ξ : ℂ) + Complex.I ≠ 0 := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp)
      have hφξ : φ (QuantumZipper.CA.cayley ξ) = pk w := by
        rw [hφz, e_pt _ (QuantumZipper.CA.cayley_ne_one hξI), hdc,
          QuantumZipper.CA.cayleyInv_cayley hξI]
        show pk (value (D.chart (realPt ξ))) = pk w
        rw [hw, vpt]
      have hm : φ (1 * QuantumZipper.CA.cayley ((ξ : ℂ) + a)) ∈ lineArc f '' Ioo s₀ s₁ := by
        rw [← hpos]
        exact mem_image_of_mem _ hξ
      rw [ha0, add_zero, one_mul, hφξ] at hm
      obtain ⟨σ'', hσ'', heq⟩ := hm
      obtain ⟨r'', hr''⟩ := hwg
      obtain ⟨τ'', hτ'', hτe''⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt r''
      exact hC.free σ'' hσ'' τ'' (Ioo_subset_Icc_self hτ'')
        (heq.trans (by rw [lineArc_mid hτ'', hτe'', hr'']))
    -- The two lines bounding the chamber.
    have L : ∃ f g : ℝ → ℂ, ProperLine f ∧ ProperLine g ∧ Below f g ∧
        (∀ z0 : ℂ, pt z0 ∈ D.U → z0 ∈ Gap f g ∧ connectedComponentIn (Gap f g) z0 = pt ⁻¹' D.U) ∧
        pole ∉ closure D.U ∧
        (∃ s s' : ℝ, s < s' ∧ D.enter = pt (f s) ∧ D.leave = pt (f s')) ∧
        D.enter ∈ pt '' range g ∧ D.leave ∈ pt '' range g ∧
        pole ∉ (I.pieces A second).2.trace ∧
        ∀ w : ℂ, pt w ∈ (I.pieces A second).2.trace → w ∈ range g := by
      open IGBlueprint.Lib.N77_4 (uc extPath Cross) in
      · have hm : 0 < I.modulus := hI.2.2.2.1
        -- Two ordered lines which avoid the upper side of a third line bound a gap avoiding it.
        have G_up : ∀ p q r : ℝ → ℂ, ProperLine p → ProperLine q → ProperLine r → Below p q →
            (∀ t, p t ∉ upSet r) → (∀ t, q t ∉ upSet r) → ∀ z ∈ Gap p q, z ∉ upSet r := by
          sorry
        -- The same for the lower side of the third line.
        have G_down : ∀ p q r : ℝ → ℂ, ProperLine p → ProperLine q → ProperLine r → Below p q →
            (∀ t, p t ∉ downSet r) → (∀ t, q t ∉ downSet r) → ∀ z ∈ Gap p q, z ∉ downSet r := by
          sorry
        -- If the contacts of two ordered lines form a final part of the lower line, the region
        -- cannot lie in their gap with two distinct contacts on its boundary.
        have CELLX : ∀ p q : ℝ → ℂ, ProperLine p → ProperLine q → Below p q →
            (∀ s s' : ℝ, s ≤ s' → p s ∈ range q → p s' ∈ range q) →
            (∀ z0 : ℂ, pt z0 ∈ D.U → z0 ∈ Gap p q) →
            ∀ e₁ e₂ : ℂ, e₁ ≠ e₂ → e₁ ∈ range p → e₁ ∈ range q → e₂ ∈ range p → e₂ ∈ range q →
            pt e₁ ∈ closure D.U → pt e₂ ∈ closure D.U → False := by
          sorry
        -- A crossing continued along the far edge to a given point is again a crossing.
        have SEG : ∀ (h : ℝ) (u : ℝ → ℂ) (P : ℂ), Cross I.modulus h u →
            (∀ t ∈ Icc (0 : ℝ) 1, (u t).re = I.modulus → t = 1) → P.re = I.modulus → P ≠ u 1 →
            ∃ v : ℝ → ℂ, Cross I.modulus h v ∧ v 1 = P ∧
              v '' Icc 0 1 = u '' Icc 0 1 ∪ segment ℝ (u 1) P := by
          sorry
        -- The lines of the two pieces bound the chamber.
        have GEN : ∀ h : ℝ, pole ∉ (I.pieces A second).1.trace → pole ∉ (I.pieces A second).2.trace →
            Cross I.modulus h (uc (I.pieces A second).1) →
            Cross I.modulus h (uc (I.pieces A second).2) →
            (∀ t ∈ Icc (0 : ℝ) 1, (uc (I.pieces A second).1 t).re = I.modulus → t = 1) →
            (∀ t ∈ Icc (0 : ℝ) 1, (uc (I.pieces A second).2 t).re = I.modulus → t = 1) →
            Below (extPath (uc (I.pieces A second).1)) (extPath (uc (I.pieces A second).2)) →
            (∀ z0 : ℂ, pt z0 ∈ D.U → z0 ∈ upSet (extPath (uc (I.pieces A second).1)) ∧
              z0 ∈ downSet (extPath (uc (I.pieces A second).2))) →
            ∃ f g : ℝ → ℂ, ProperLine f ∧ ProperLine g ∧ Below f g ∧
              (∀ z0 : ℂ, pt z0 ∈ D.U → z0 ∈ Gap f g ∧
                connectedComponentIn (Gap f g) z0 = pt ⁻¹' D.U) ∧
              pole ∉ closure D.U ∧
              (∃ s s' : ℝ, s < s' ∧ D.enter = pt (f s) ∧ D.leave = pt (f s')) ∧
              D.enter ∈ pt '' range g ∧ D.leave ∈ pt '' range g ∧
              pole ∉ (I.pieces A second).2.trace ∧
              ∀ w : ℂ, pt w ∈ (I.pieces A second).2.trace → w ∈ range g := by
          sorry
        cases second with
        | true =>
          have pB : pole ∉ (I.pieces A true).1.trace := sorry
          have pC : pole ∉ (I.pieces A true).2.trace := sorry
          have CB : Cross I.modulus I.force (uc (I.pieces A true).1) := sorry
          have CC : Cross I.modulus I.force (uc (I.pieces A true).2) := sorry
          have eB : ∀ t ∈ Icc (0 : ℝ) 1, (uc (I.pieces A true).1 t).re = I.modulus → t = 1 := sorry
          have eC : ∀ t ∈ Icc (0 : ℝ) 1, (uc (I.pieces A true).2 t).re = I.modulus → t = 1 := sorry
          have hBC : Below (extPath (uc (I.pieces A true).1)) (extPath (uc (I.pieces A true).2)) :=
            sorry
          have hDU : ∀ z0 : ℂ, pt z0 ∈ D.U → z0 ∈ upSet (extPath (uc (I.pieces A true).1)) ∧
              z0 ∈ downSet (extPath (uc (I.pieces A true).2)) := sorry
          exact GEN I.force pB pC CB CC eB eC hBC hDU
        | false =>
          have pB : pole ∉ (I.pieces A false).1.trace := sorry
          have pC : pole ∉ (I.pieces A false).2.trace := sorry
          have CB : Cross I.modulus I.driver (uc (I.pieces A false).1) := sorry
          have CC : Cross I.modulus I.driver (uc (I.pieces A false).2) := sorry
          have eB : ∀ t ∈ Icc (0 : ℝ) 1, (uc (I.pieces A false).1 t).re = I.modulus → t = 1 := sorry
          have eC : ∀ t ∈ Icc (0 : ℝ) 1, (uc (I.pieces A false).2 t).re = I.modulus → t = 1 := sorry
          have hBC : Below (extPath (uc (I.pieces A false).1)) (extPath (uc (I.pieces A false).2)) :=
            sorry
          have hDU : ∀ z0 : ℂ, pt z0 ∈ D.U → z0 ∈ upSet (extPath (uc (I.pieces A false).1)) ∧
              z0 ∈ downSet (extPath (uc (I.pieces A false).2)) := sorry
          exact GEN I.driver pB pC CB CC eB eC hBC hDU
    obtain ⟨f, g, hf, hg, hfg, hc, hp, he, hen, hlv, hCp, hC⟩ := L
    have hmem : D.chart (realPt x) ∈ (I.pieces A second).2.trace := harc.self_of_nhds
    obtain ⟨w, hw⟩ : ∃ w : ℂ, D.chart (realPt x) = pt w := by
      induction hq : D.chart (realPt x) using OnePoint.rec with
      | infty => rw [hq] at hmem; exact absurd hmem hCp
      | coe z => exact ⟨z, rfl⟩
    exact R f g hf hg hfg hc hp he hen hlv x hx w hw (hC w (hw ▸ hmem))

end IGBlueprint.E3
