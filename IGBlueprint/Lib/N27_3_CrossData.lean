import IGBlueprint.Lib.N27_3CrossDefs
import IGBlueprint.Lib.N27_3_Match
import IGBlueprint.Lib.N42_1Angle
import InteractingSLE.Spec.Provider.IsFlowLine_crosses_of_lt_of_contact
import InteractingSLE.Spec.Supplement.GW4IdentHull
import InteractingSLE.Spec.Sec7.SideHeightGeom
import InteractingSLE.Spec.Sec7.LocalExtGChart

/-! Node 27.3, negative gap: the first contact of the two gate lines is a crossing. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper

/-- A flow line starts at its root and is not constant on any interval of its lifetime. -/
theorem ae_flow_nonconstant {Ω : Type} [MeasurableSpace Ω] {k : ℝ} {b : Steps} {x θ : ℝ}
    {P : Measure Ω} {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ) :
    ∀ᵐ ω ∂P, η ω 0 = (x : ℂ) ∧
      ∀ s s' : ℝ≥0, s < s' → (s' : ℝ≥0∞) < ζ ω → ¬ ∀ r ∈ Icc s s', η ω r = η ω s := by
  obtain ⟨h', F, W, VL, VR, B, -, hC, hgen⟩ := hF
  filter_upwards [hgen, hC.1.2.2.2.2] with ω hg hp
  refine ⟨sub_eq_zero.1 hg.1, fun s s' hss hs' hc => ?_⟩
  have hwc : ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω} := hp.2.2.2.1
  set V : ℝ → ℝ := fun r => W (min r.toNNReal s') ω with hVdef
  have hV : Continuous V := hwc.comp_continuous (continuous_real_toNNReal.min continuous_const)
    fun r => (ENNReal.coe_le_coe.2 (min_le_right _ _)).trans_lt hs'
  set γ : ℝ≥0 → ℂ := fun t => η ω t - x with hγ
  set m : ℝ≥0 := (s + s') / 2 with hm
  have hsm : s < m := left_lt_add_div_two.2 hss
  have hms : m < s' := add_div_two_lt_right.2 hss
  have hHull : ∀ t : ℝ≥0, t < s' → fwdHull V t = InteractingSLE.fillH (γ '' Icc 0 t) := by
    intro t ht
    have htz : (t : ℝ≥0∞) < ζ ω := (ENNReal.coe_lt_coe.2 ht).trans hs'
    rw [← InteractingSLE.Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hg htz]
    refine InteractingSLE.LocalExt.fwdHull_congr_of_eqOn_of_lt t.2 (NNReal.coe_lt_coe.2 ht)
      fun r hr => ?_
    show W (min r.toNNReal s') ω = W r.toNNReal ω
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr.2)]
  have hsame : γ '' Icc 0 m = γ '' Icc 0 s := by
    refine subset_antisymm ?_ (image_mono (Icc_subset_Icc_right hsm.le))
    rintro z ⟨r, hr, rfl⟩
    by_cases hrs : r ≤ s
    · exact ⟨r, ⟨hr.1, hrs⟩, rfl⟩
    · refine ⟨s, ⟨zero_le, le_rfl⟩, ?_⟩
      show η ω s - x = η ω r - x
      rw [hc r ⟨le_of_not_ge hrs, hr.2.trans hms.le⟩]
  have he : (⟨fwdHull V s, isHPHull_fwdHull hV s.2⟩ : HPHull) =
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

/-- The native clock of a simple completed flow line, inverted on the lifetime. -/
theorem exists_liveParam {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {k θ x : ℝ} (hr : N5_2.Regular η ζ)
    (hsimp : (completedTrace η ζ).Simple) (h0 : (completedTrace η ζ).start = realPt x)
    (hfin : ∀ t ∈ Ico (0 : ℝ) 1, (completedTrace η ζ).run t ≠ pole)
    (htr : (completedTrace η ζ).trace ⊆ closure half) (hη0 : η 0 = (x : ℂ))
    (hnc : ∀ s s' : ℝ≥0, s < s' → (s' : ℝ≥0∞) < ζ → ¬ ∀ r ∈ Icc s s', η r = η s) :
    ∃ A : LiveParam (boundaryPassage k θ (completedTrace η ζ)),
      A.η = η ∧ A.life = ζ ∧ (boundaryPassage k θ (completedTrace η ζ)).pos 0 = (x : ℂ) := by
  set c := completedTrace η ζ with hc
  have hrun0 : c.run 0 = realPt x := h0
  have hL : 0 < Curve.clock (N5_2.rawOf (N5_2.ctFun η ζ)) 1 := by
    refine N4_6Lifted.clock_pos_of_nonsingleton fun hsub => ?_
    have h1 : c.run 0 ∈ c.trace := ⟨0, unitInterval.zero_mem, rfl⟩
    have h2 : c.run 1 ∈ c.trace := ⟨1, unitInterval.one_mem, rfl⟩
    exact zero_ne_one (hsimp unitInterval.zero_mem unitInterval.one_mem (hsub h1 h2))
  set κ := N5_2.capacityClock η ζ with hκ
  have hrun : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ → c.run (κ t) = pt (η t) := fun t ht =>
    N5_2.capacityClock_run hr hL ht
  have hmono : Monotone κ := N5_2.capacityClock_mono η ζ
  have hζ : 0 < ζ := by
    refine pos_iff_ne_zero.2 fun hz => ?_
    have key : ∀ u ∈ Ico (0 : ℝ) 1, c.run u = pt (η 0) := by
      intro u hu
      have hmem : c.run u ∈ c.trace := ⟨u, ⟨hu.1, hu.2.le⟩, rfl⟩
      have hne := hfin u hu
      obtain ⟨z, hz'⟩ := OnePoint.ne_infty_iff_exists.1 hne
      rw [← hz'] at hmem ⊢
      obtain ⟨t, ht, hte⟩ := N5_2.capacity_of_finiteTrace hr hmem
      rw [hz] at ht
      have : t = 0 := nonpos_iff_eq_zero.1 (by exact_mod_cast ht)
      rw [← hte, this]
      rfl
    have h1 := key 0 ⟨le_rfl, one_pos⟩
    have h2 := key (1 / 2) ⟨by norm_num, by norm_num⟩
    have := hsimp (show (0 : ℝ) ∈ unitInterval from unitInterval.zero_mem)
      (show (1 / 2 : ℝ) ∈ unitInterval by constructor <;> norm_num) (h1.trans h2.symm)
    norm_num at this
  have hstrict : ∀ s s' : ℝ≥0, s < s' → (s' : ℝ≥0∞) < ζ → κ s < κ s' := by
    intro s s' hss hs'
    refine lt_of_le_of_ne (hmono hss.le) fun heq => hnc s s' hss hs' fun r hr' => ?_
    have hκr : κ r = κ s := le_antisymm (heq ▸ hmono hr'.2) (hmono hr'.1)
    have hrz : (r : ℝ≥0∞) ≤ ζ := (ENNReal.coe_le_coe.2 hr'.2).trans hs'.le
    have hsz : (s : ℝ≥0∞) ≤ ζ := (ENNReal.coe_le_coe.2 hss.le).trans hs'.le
    have h1 := hrun r hrz
    rw [hκr, hrun s hsz] at h1
    exact (OnePoint.coe_injective h1).symm
  have hbetween : ∀ s : ℝ≥0, (s : ℝ≥0∞) < ζ → ∃ s' : ℝ≥0, s < s' ∧ (s' : ℝ≥0∞) < ζ := by
    intro s hs
    obtain ⟨s', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs
    exact ⟨s', ENNReal.coe_lt_coe.1 h1, h2⟩
  have hinj : InjOn η {t | (t : ℝ≥0∞) ≤ ζ} := by
    have key : ∀ s s' : ℝ≥0, s < s' → (s' : ℝ≥0∞) ≤ ζ → η s ≠ η s' := by
      intro s s' hss hs' he
      have hsz : (s : ℝ≥0∞) < ζ := (ENNReal.coe_lt_coe.2 hss).trans_le hs'
      obtain ⟨m, hm1, hm2⟩ := exists_between hss
      have hmz : (m : ℝ≥0∞) < ζ := (ENNReal.coe_lt_coe.2 hm2).trans_le hs'
      have h1 := hstrict s m hm1 hmz
      have h2 : κ m ≤ κ s' := hmono hm2.le
      have h3 : c.run (κ s) = c.run (κ s') := by rw [hrun s hsz.le, hrun s' hs', he]
      have h4 := hsimp (κ s).2 (κ s').2 h3
      exact (h1.trans_le h2).ne (Subtype.ext h4)
    intro s hs s' hs' he
    rcases lt_trichotomy s s' with h | h | h
    · exact (key s s' h hs' he).elim
    · exact h
    · exact (key s' s h hs he.symm).elim
  have hlt1 : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → (κ t : ℝ) < 1 := fun t ht =>
    (N5_2.capacityClock_lt_one hr hinj hζ ht.le).2 ht
  have hκ0 : (κ 0 : ℝ) = 0 := by
    have h1 := hrun 0 (by simp)
    rw [hη0] at h1
    exact hsimp (κ 0).2 unitInterval.zero_mem (h1.trans hrun0.symm)
  have hsurj : ∀ u ∈ Ico (0 : ℝ) 1, ∃ t : ℝ≥0, (t : ℝ≥0∞) < ζ ∧ (κ t : ℝ) = u := by
    intro u hu
    have hmem : c.run u ∈ c.trace := ⟨u, ⟨hu.1, hu.2.le⟩, rfl⟩
    obtain ⟨z, hz'⟩ := OnePoint.ne_infty_iff_exists.1 (hfin u hu)
    rw [← hz'] at hmem
    obtain ⟨t, ht, hte⟩ := N5_2.capacity_of_finiteTrace hr hmem
    have h1 : c.run (κ t) = c.run u := by rw [hrun t ht, hte]; exact hz'
    have h2 : (κ t : ℝ) = u := hsimp (κ t).2 ⟨hu.1, hu.2.le⟩ h1
    exact ⟨t, (N5_2.capacityClock_lt_one hr hinj hζ ht).1 (h2 ▸ hu.2), h2⟩
  set S : Set ℝ≥0 := {t | (t : ℝ≥0∞) < ζ} with hS
  set F : ℝ≥0 → ℝ := fun t => (κ t : ℝ) with hFdef
  set q : ℝ → ℝ≥0 := Function.invFunOn F S with hq
  have hFmono : StrictMonoOn F S := fun s _ s' hs' h => hstrict s s' h hs'
  have hqS : ∀ u ∈ Ico (0 : ℝ) 1, q u ∈ S ∧ F (q u) = u := by
    intro u hu
    have hex : ∃ a ∈ S, F a = u := by
      obtain ⟨t, ht, he⟩ := hsurj u hu
      exact ⟨t, ht, he⟩
    exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩
  have h0S : (0 : ℝ≥0) ∈ S := by simpa [hS] using hζ
  have hqF : ∀ t ∈ S, q (F t) = t := by
    intro t ht
    have hu : F t ∈ Ico (0 : ℝ) 1 := ⟨(κ t).2.1, hlt1 t ht⟩
    obtain ⟨h1, h2⟩ := hqS _ hu
    exact hFmono.injOn h1 ht h2
  have hq0 : q 0 = 0 := by
    have := hqF 0 h0S
    rwa [show F 0 = 0 from hκ0] at this
  have hqmono : StrictMonoOn q (Ico 0 1) := by
    intro u hu v hv huv
    obtain ⟨-, h1⟩ := hqS u hu
    obtain ⟨-, h2⟩ := hqS v hv
    refine lt_of_not_ge fun hle => ?_
    have : F (q v) ≤ F (q u) := hmono hle
    rw [h1, h2] at this
    exact absurd huv (not_lt.2 this)
  have hqcont : ContinuousOn q (Ico 0 1) := by
    intro u hu
    obtain ⟨hz, hFz⟩ := hqS u hu
    rw [ContinuousWithinAt, tendsto_order]
    refine ⟨fun a ha => ?_, fun d hd => ?_⟩
    · obtain ⟨r, har, hrq⟩ := exists_between ha
      have hrS : r ∈ S := (ENNReal.coe_lt_coe.2 hrq).trans hz
      have hlt : F r < u := hFz ▸ hFmono hrS hz hrq
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt)] with v hv hvr
      obtain ⟨-, h2⟩ := hqS v hv
      refine har.trans (lt_of_not_ge fun hle => ?_)
      have : F (q v) ≤ F r := hmono hle
      rw [h2] at this
      exact absurd hvr (not_lt.2 this)
    · have hmin : (q u : ℝ≥0∞) < min ζ d := lt_min hz (ENNReal.coe_lt_coe.2 hd)
      obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hmin
      have hrS : r ∈ S := h2.trans_le (min_le_left _ _)
      have hrd : r < d := ENNReal.coe_lt_coe.1 (h2.trans_le (min_le_right _ _))
      have hlt : u < F r := hFz ▸ hFmono hz hrS (ENNReal.coe_lt_coe.1 h1)
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with v hv hvr
      obtain ⟨-, h3⟩ := hqS v hv
      refine lt_of_not_ge fun hle => ?_
      have : F r ≤ F (q v) := hmono (hrd.le.trans hle)
      rw [h3] at this
      exact absurd hvr (not_lt.2 this)
  have hqon : BijOn q (Ico 0 1) {r | (r : ℝ≥0∞) < ζ} :=
    ⟨fun u hu => (hqS u hu).1, hqmono.injOn,
      fun t ht => ⟨F t, ⟨(κ t).2.1, hlt1 t ht⟩, hqF t ht⟩⟩
  obtain ⟨-, hainj, hacont⟩ := passage_data (k := k) (θ := θ) hsimp h0 htr hfin
  have hpos : ∀ u ∈ Ico (0 : ℝ) 1, η (q u) = (boundaryPassage k θ c).pos u := by
    intro u hu
    obtain ⟨h1, h2⟩ := hqS u hu
    have h3 := hrun (q u) (le_of_lt h1)
    rw [show ((κ (q u) : unitInterval) : ℝ) = u from h2] at h3
    change η (q u) = value (c.run u)
    rw [h3]
    rfl
  refine ⟨⟨η, ζ, q, hq0, hqmono, hqcont, hqon, hpos, hainj, hacont⟩, rfl, rfl, ?_⟩
  change value (c.run 0) = x
  rw [hrun0]
  rfl

theorem liveParam_lt {a : Passage} (A : LiveParam a) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    (A.q u : ℝ≥0∞) < A.life := A.onto.mapsTo hu

theorem isFirstContact_symm {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞} {s t : ℝ≥0}
    (h : InteractingSLE.IsFirstContact η₁ ζ₁ η₂ ζ₂ s t) :
    InteractingSLE.IsFirstContact η₂ ζ₂ η₁ ζ₁ t s :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun s' t' hs ht he => (h.2.2.2 t' s' ht hs he.symm).symm⟩

/-- The oriented contact is the first contact of the two native curves. -/
theorem firstContact_eq {a b : Passage} (A : LiveParam a) (B : LiveParam b) {T s t x y : ℝ}
    (haI : a.I = Ioo 0 1) (hbI : b.I = Ioo 0 1) (hx : a.pos 0 = (x : ℂ)) (hy : b.pos 0 = (y : ℂ))
    (hxy : x ≠ y) (haT : a.gateArc T) (hbt : b.gateArc t) (hf : a.firstAt b T s t)
    {sa tb : ℝ≥0} (hc : InteractingSLE.IsFirstContact A.η A.life B.η B.life sa tb) :
    sa = A.q s ∧ tb = B.q t := by
  obtain ⟨-, hsT, hiso, hfresh, hst, hdis⟩ := hf
  have hs : s ∈ Ioo (0 : ℝ) 1 := haI ▸ hiso.2.1.1
  have ht : t ∈ Ioo (0 : ℝ) 1 := hbI ▸ hfresh.2.1.1
  have hsI := Ioo_subset_Ico_self hs
  have htI := Ioo_subset_Ico_self ht
  have heq : A.η (A.q s) = B.η (B.q t) := by rw [A.pos s hsI, B.pos t htI, hst]
  obtain ⟨hle1, hle2⟩ := hc.2.2.2 _ _ (liveParam_lt A hsI).le (liveParam_lt B htI).le heq
  have hsa : (sa : ℝ≥0∞) < A.life := (ENNReal.coe_le_coe.2 hle1).trans_lt (liveParam_lt A hsI)
  have htb : (tb : ℝ≥0∞) < B.life := (ENNReal.coe_le_coe.2 hle2).trans_lt (liveParam_lt B htI)
  obtain ⟨u, hu, rfl⟩ := A.onto.surjOn hsa
  obtain ⟨w, hw, rfl⟩ := B.onto.surjOn htb
  have hus : u ≤ s := (A.mono.le_iff_le hu hsI).1 hle1
  have hwt : w ≤ t := (B.mono.le_iff_le hw htI).1 hle2
  have huw : a.pos u = b.pos w := by
    rw [← A.pos u hu, ← B.pos w hw]
    exact hc.2.2.1
  have hreal : ∀ z : ℝ, (z : ℂ) ∉ H := fun z hz => by
    have h0 : (0 : ℝ) < ((z : ℂ)).im := hz
    rw [Complex.ofReal_im] at h0
    exact lt_irrefl _ h0
  have haH : ∀ v, 0 < v → v ≤ s → a.pos v ∈ H := fun v h1 h2 => haT.2.2.2 ⟨h1, h2.trans hsT.le⟩
  have hbH : ∀ v, 0 < v → v ≤ t → b.pos v ∈ H := fun v h1 h2 => hbt.2.2.2 ⟨h1, h2⟩
  have hw' : w = t := by
    by_contra hne
    have hwlt : w < t := lt_of_le_of_ne hwt hne
    rcases hu.1.eq_or_lt with hu0 | hu0
    · rcases hw.1.eq_or_lt with hw0 | hw0
      · rw [← hu0, ← hw0, hx, hy] at huw
        exact hxy (Complex.ofReal_injective huw)
      · rw [← hu0, hx] at huw
        exact hreal x (huw ▸ hbH w hw0 hwt)
    · rcases hw.1.eq_or_lt with hw0 | hw0
      · rw [← hw0, hy] at huw
        exact hreal y (huw ▸ haH u hu0 hus)
      · exact Set.disjoint_left.1 hdis ⟨w, ⟨hbI ▸ ⟨hw0, hw.2⟩, hwlt⟩, huw.symm⟩
          ⟨u, ⟨haI ▸ ⟨hu0, hu.2⟩, hus.trans hsT.le⟩, rfl⟩
  have hu' : u = s := A.simple hu hsI (by rw [huw, hw', hst])
  exact ⟨by rw [hu'], by rw [hw']⟩

/-- Noncontainment of the incoming native arm, read on the two passages. -/
theorem passage_noncontainment {a b : Passage} (A : LiveParam a) (B : LiveParam b) {s t : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hN : ∀ c c' : ℝ≥0, B.q t ≤ c → c < c' → (c' : ℝ≥0∞) ≤ B.life →
      ¬ B.η '' Ioo c c' ⊆ A.η '' {r : ℝ≥0 | A.q s ≤ r ∧ (r : ℝ≥0∞) < A.life}) :
    ∀ v ∈ Ioo t 1, ¬ b.pos '' Ioo t v ⊆ a.pos '' Ico s 1 := by
  intro v hv hsub
  have hsI := Ioo_subset_Ico_self hs
  have htI := Ioo_subset_Ico_self ht
  have hvI : v ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le.trans hv.1.le, hv.2⟩
  refine hN (B.q t) (B.q v) le_rfl (B.mono htI hvI hv.1) (liveParam_lt B hvI).le ?_
  rintro z ⟨r, hr, rfl⟩
  have hrl : (r : ℝ≥0∞) < B.life := (ENNReal.coe_lt_coe.2 hr.2).trans (liveParam_lt B hvI)
  obtain ⟨w, hw, rfl⟩ := B.onto.surjOn hrl
  have h1 : t < w := (B.mono.lt_iff_lt htI hw).1 hr.1
  have h2 : w < v := (B.mono.lt_iff_lt hw hvI).1 hr.2
  obtain ⟨u, hu, he⟩ := hsub ⟨w, ⟨h1, h2⟩, rfl⟩
  have huI : u ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le.trans hu.1, hu.2⟩
  refine ⟨A.q u, ⟨(A.mono.le_iff_le hsI huI).2 hu.1, liveParam_lt A huI⟩, ?_⟩
  rw [A.pos u huI, B.pos w hw, he]

theorem lam_pos' {k : ℝ} (hk : flowing k) : 0 < lam k := by
  have : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  unfold lam InteractingSLE.sleLambda
  positivity

theorem lam_avoid {k : ℝ} (hk : flowing k) : lam k * (k / 2 - 2) = -(π * chi k) := by
  have h := N42_1Angle.chi_lam_ratio hk.1
  have hl := (lam_pos' hk).ne'
  unfold avoid at h
  have h' : π * chi k = -(k / 2 - 2) * lam k := by
    rw [← h, mul_div_assoc', div_mul_cancel₀ _ hl]
  rw [h']
  ring

theorem crossData_ae {k : ℝ} (hk : flowing k) (g : GatePair) (hg : g.valid k) :
    ∀ᵐ h ∂g.steps.law, ∀ e T s t, Oriented k g h e T s t →
      e.sign * g.height k < 0 → lam k * (k / 2 - 2) < e.sign * g.height k →
      CrossData k g h e s t := by
  obtain ⟨hb, hxy, hfx, hfy⟩ := hg
  obtain ⟨η₁, ζ₁, hF₁, hL₁⟩ := ae_line_flow hk hb g.x g.α
  obtain ⟨η₂, ζ₂, hF₂, hL₂⟩ := ae_line_flow hk hb g.y g.β
  have hm := N42_1WordField.steps_mean_spec hb
  have hB : IsGFFWithBoundaryData g.steps.law id g.steps.value g.steps.changes :=
    N42_1WordField.gffLaw_boundary g.steps.changes.finite_toSet hm
  have hmi : LocallyIntegrableOn g.steps.mean (points hWin) :=
    ContinuousOn.locallyIntegrableOn
      (fun z hz => (hm.1 z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  have : IsProbabilityMeasure g.steps.law :=
    N25_2.isProbabilityMeasure_gffLaw
      (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl) hmi
  have hright : ∀ᵐ h ∂g.steps.law, g.x < g.y → g.α < g.β → g.β < g.α + π →
      ∀ s t : ℝ≥0, (s : ℝ≥0∞) < ζ₂ h → (t : ℝ≥0∞) < ζ₁ h → η₂ h s = η₁ h t →
        ∃ s₀ t₀ : ℝ≥0, IsFirstContact (η₂ h) (ζ₂ h) (η₁ h) (ζ₁ h) s₀ t₀ ∧
          CrossesFromRightAt (η₂ h) (ζ₂ h) s₀ (η₁ h) (ζ₁ h) t₀ ∧
          (∀ a a' : ℝ≥0, s₀ ≤ a → a < a' → (a' : ℝ≥0∞) ≤ ζ₂ h →
            ¬ η₂ h '' Ioo a a' ⊆ η₁ h '' {t : ℝ≥0 | t₀ ≤ t ∧ (t : ℝ≥0∞) < ζ₁ h}) ∧
          ∀ c c' : ℝ≥0, t₀ ≤ c → c < c' → (c' : ℝ≥0∞) ≤ ζ₁ h →
            ¬ η₁ h '' Ioo c c' ⊆ η₂ h '' {s : ℝ≥0 | s₀ ≤ s ∧ (s : ℝ≥0∞) < ζ₂ h} := by
    by_cases hc : g.x < g.y ∧ g.α < g.β ∧ g.β < g.α + π
    · exact (InteractingSLE.Spec.Provider.IsFlowLine_crosses_of_lt_of_contact (κ := k)
        (hκ := hk.1) (hκ4 := hk.2) (b := g.steps.value) (jumps := g.steps.changes) (hb := hb)
        (x₁ := g.y) (x₂ := g.x) (θ₁ := g.β) (θ₂ := g.α) (hθ := hc.2.1) (hθπ := hc.2.2)
        (P := g.steps.law) (h := id) (hh := hB) (hη₁ := hF₂) (hη₂ := hF₁) (hx := hc.1)).1.mono
        fun h hh _ _ _ => hh
    · exact ae_of_all _ fun h a b c => (hc ⟨a, b, c⟩).elim
  have hleft : ∀ᵐ h ∂g.steps.law, g.y < g.x → g.β < g.α → g.α < g.β + π →
      ∀ s t : ℝ≥0, (s : ℝ≥0∞) < ζ₁ h → (t : ℝ≥0∞) < ζ₂ h → η₁ h s = η₂ h t →
        ∃ s₀ t₀ : ℝ≥0, IsFirstContact (η₁ h) (ζ₁ h) (η₂ h) (ζ₂ h) s₀ t₀ ∧
          CrossesFromRightAt (η₁ h) (ζ₁ h) s₀ (η₂ h) (ζ₂ h) t₀ ∧
          (∀ a a' : ℝ≥0, s₀ ≤ a → a < a' → (a' : ℝ≥0∞) ≤ ζ₁ h →
            ¬ η₁ h '' Ioo a a' ⊆ η₂ h '' {t : ℝ≥0 | t₀ ≤ t ∧ (t : ℝ≥0∞) < ζ₂ h}) ∧
          ∀ c c' : ℝ≥0, t₀ ≤ c → c < c' → (c' : ℝ≥0∞) ≤ ζ₂ h →
            ¬ η₂ h '' Ioo c c' ⊆ η₁ h '' {s : ℝ≥0 | s₀ ≤ s ∧ (s : ℝ≥0∞) < ζ₁ h} := by
    by_cases hc : g.y < g.x ∧ g.β < g.α ∧ g.α < g.β + π
    · exact (InteractingSLE.Spec.Provider.IsFlowLine_crosses_of_lt_of_contact (κ := k)
        (hκ := hk.1) (hκ4 := hk.2) (b := g.steps.value) (jumps := g.steps.changes) (hb := hb)
        (x₁ := g.x) (x₂ := g.y) (θ₁ := g.α) (θ₂ := g.β) (hθ := hc.2.1) (hθπ := hc.2.2)
        (P := g.steps.law) (h := id) (hh := hB) (hη₁ := hF₁) (hη₂ := hF₂) (hx := hc.1)).1.mono
        fun h hh _ _ _ => hh
    · exact ae_of_all _ fun h a b c => (hc ⟨a, b, c⟩).elim
  filter_upwards [N27_4.ae_steps_line_simple hk hb hfx, N27_4.ae_steps_line_simple hk hb hfy,
    hL₁, hL₂, N5_2.ae_continuousOn hF₁, N5_2.ae_continuousOn hF₂,
    N5_2.ae_transient hk.1 (N5_2.word_ordered g.steps k g.x g.α) hF₁,
    N5_2.ae_transient hk.1 (N5_2.word_ordered g.steps k g.y g.β) hF₂,
    ae_flow_nonconstant hF₁, ae_flow_nonconstant hF₂, hright, hleft]
    with h hsx hsy e₁ e₂ hc₁ hc₂ ht₁ ht₂ hn₁ hn₂ hR hL e T s t hor hneg hwide
  obtain ⟨hord, hTa, htb, hfirst, -⟩ := hor
  rw [e₁] at hsx
  rw [e₂] at hsy
  have ea : g.first k h = boundaryPassage k g.α (completedTrace (η₁ h) (ζ₁ h)) := by
    show boundaryPassage k g.α (g.steps.line k g.x g.α h) = _
    rw [e₁]
  have eb : g.second k h = boundaryPassage k g.β (completedTrace (η₂ h) (ζ₂ h)) := by
    show boundaryPassage k g.β (g.steps.line k g.y g.β h) = _
    rw [e₂]
  obtain ⟨A, hAη, hAl, hA0⟩ := exists_liveParam (k := k) (θ := g.α) ⟨hc₁, ht₁⟩ hsx.1 hsx.2.1 hsx.2.2.2
    hsx.2.2.1 hn₁.1 hn₁.2
  obtain ⟨B, hBη, hBl, hB0⟩ := exists_liveParam (k := k) (θ := g.β) ⟨hc₂, ht₂⟩ hsy.1 hsy.2.1 hsy.2.2.2
    hsy.2.2.1 hn₂.1 hn₂.2
  have haI : (g.first k h).I = Ioo (0 : ℝ) 1 := rfl
  have hbI : (g.second k h).I = Ioo (0 : ℝ) 1 := rfl
  have hs : s ∈ Ioo (0 : ℝ) 1 := haI ▸ hfirst.2.2.1.2.1.1
  have ht : t ∈ Ioo (0 : ℝ) 1 := hbI ▸ hfirst.2.2.2.1.2.1.1
  have hsI := Ioo_subset_Ico_self hs
  have htI := Ioo_subset_Ico_self ht
  have hst : (g.first k h).pos s = (g.second k h).pos t := hfirst.2.2.2.2.1
  unfold CrossData
  dsimp only
  generalize hga : g.first k h = a at hTa hfirst haI hst ea ⊢
  generalize hgb : g.second k h = b at htb hfirst hbI hst eb ⊢
  subst ea eb
  have heq : A.η (A.q s) = B.η (B.q t) := by rw [A.pos s hsI, B.pos t htI, hst]
  have hπ := lam_avoid hk
  have hchi := chi_pos' hk
  have hhe : g.height k = (g.α - g.β) * chi k := rfl
  cases e
  case right =>
    have hsg : (Side.right).sign = 1 := rfl
    rw [hsg, one_mul] at hord hneg hwide
    have h1 : g.x < g.y := by linarith
    have h2 : g.α < g.β := by
      by_contra hn
      rw [hhe] at hneg
      exact absurd hneg (not_lt.2 (mul_nonneg (by linarith [not_lt.1 hn]) hchi.le))
    have h3 : g.β < g.α + π := by
      rw [hπ, hhe, ← neg_mul] at hwide
      have := lt_of_mul_lt_mul_right hwide hchi.le
      linarith
    have hBt : (B.q t : ℝ≥0∞) < ζ₂ h := (liveParam_lt B htI).trans_eq hBl
    have hAs : (A.q s : ℝ≥0∞) < ζ₁ h := (liveParam_lt A hsI).trans_eq hAl
    obtain ⟨s₀, t₀, hfc0, hcross0, hN0, -⟩ := hR h1 h2 h3 (B.q t) (A.q s) hBt hAs
      ((congrFun hBη _).symm.trans (heq.symm.trans (congrFun hAη _)))
    have hfc : InteractingSLE.IsFirstContact B.η B.life A.η A.life s₀ t₀ := by
      rw [hBη, hBl, hAη, hAl]; exact hfc0
    have hcross : InteractingSLE.CrossesFromRightAt B.η B.life s₀ A.η A.life t₀ := by
      rw [hBη, hBl, hAη, hAl]; exact hcross0
    have hN : ∀ c c' : ℝ≥0, s₀ ≤ c → c < c' → (c' : ℝ≥0∞) ≤ B.life →
        ¬ B.η '' Ioo c c' ⊆ A.η '' {r : ℝ≥0 | t₀ ≤ r ∧ (r : ℝ≥0∞) < A.life} := by
      rw [hBη, hBl, hAη, hAl]; exact hN0
    obtain ⟨e1, e2⟩ := firstContact_eq A B haI hbI hA0 hB0 hxy hTa htb hfirst
      (isFirstContact_symm hfc)
    rw [e1, e2] at hfc hcross hN
    exact ⟨A, B, hA0, hB0, isFirstContact_symm hfc, hcross,
      passage_noncontainment A B hs ht hN⟩
  case left =>
    have hsg : (Side.left).sign = -1 := rfl
    rw [hsg] at hord hneg hwide
    have h1 : g.y < g.x := by linarith
    have h2 : g.β < g.α := by
      by_contra hn
      rw [hhe] at hneg
      have : (g.α - g.β) * chi k ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 hn]) hchi.le
      linarith
    have h3 : g.α < g.β + π := by
      rw [hπ, hhe] at hwide
      have h4 : (g.α - g.β) * chi k < π * chi k := by linarith
      have := lt_of_mul_lt_mul_right h4 hchi.le
      linarith
    have hBt : (B.q t : ℝ≥0∞) < ζ₂ h := (liveParam_lt B htI).trans_eq hBl
    have hAs : (A.q s : ℝ≥0∞) < ζ₁ h := (liveParam_lt A hsI).trans_eq hAl
    obtain ⟨s₀, t₀, hfc0, hcross0, -, hN0⟩ := hL h1 h2 h3 (A.q s) (B.q t) hAs hBt
      ((congrFun hAη _).symm.trans (heq.trans (congrFun hBη _)))
    have hfc : InteractingSLE.IsFirstContact A.η A.life B.η B.life s₀ t₀ := by
      rw [hBη, hBl, hAη, hAl]; exact hfc0
    have hcross : InteractingSLE.CrossesFromRightAt A.η A.life s₀ B.η B.life t₀ := by
      rw [hBη, hBl, hAη, hAl]; exact hcross0
    have hN : ∀ c c' : ℝ≥0, t₀ ≤ c → c < c' → (c' : ℝ≥0∞) ≤ B.life →
        ¬ B.η '' Ioo c c' ⊆ A.η '' {r : ℝ≥0 | s₀ ≤ r ∧ (r : ℝ≥0∞) < A.life} := by
      rw [hBη, hBl, hAη, hAl]; exact hN0
    obtain ⟨e1, e2⟩ := firstContact_eq A B haI hbI hA0 hB0 hxy hTa htb hfirst hfc
    rw [e1, e2] at hfc hcross hN
    exact ⟨A, B, hA0, hB0, hfc, hcross, passage_noncontainment A B hs ht hN⟩

end IGBlueprint.Lib.N27_3
