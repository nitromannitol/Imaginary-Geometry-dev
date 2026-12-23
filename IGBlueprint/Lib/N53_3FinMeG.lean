import IGBlueprint.Lib.N46_2FinRcA
import IGBlueprint.Lib.N53_1FinEEra
import IGBlueprint.Lib.N53_1FinCRaw

/-!
# Node 53.3, `MeasStep`: the time of the filling path as a function of the spherical area

`tour`: the past of a label, read in spherical area, is the path `S` after a strictly increasing change of time from `(0, A]` onto the times up to the label.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N53_3Fin.Me

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N53_1Fin (phy estp_sig)
open IGBlueprint.Lib.N46_2Fin (ar ar_strict ar_cont ar_zero sTime_eq cut_run cut_sTime sPath_at past_sPath areaStep)
open IGBlueprint.Lib.N29_5Fin (lt)

/-- The inverse of a strictly increasing change of time. -/
theorem inv_fun {κ : ℝ → ℝ} {A : ℝ} (h1 : StrictMonoOn κ (Icc 0 1)) (h2 : ContinuousOn κ (Icc 0 1)) (h3 : κ 0 = 0) (h4 : κ 1 = A) :
    ∃ g : ℝ → ℝ, MapsTo g (Icc 0 A) (Icc 0 1) ∧ ContinuousOn g (Icc 0 A) ∧ StrictMonoOn g (Icc 0 A) ∧ (∀ a ∈ Icc 0 A, κ (g a) = a) ∧
      ∀ u ∈ Icc (0:ℝ) 1, g (κ u) = u := by
  have hs : ∀ a ∈ Icc 0 A, ∃ u ∈ Icc (0:ℝ) 1, κ u = a := fun a ha => intermediate_value_Icc zero_le_one h2 (by rw [h3, h4]; exact ha)
  choose! g g1 g2 using hs
  have hm : ∀ u ∈ Icc (0:ℝ) 1, κ u ∈ Icc 0 A := fun u hu => by
    rw [← h3, ← h4]
    exact ⟨h1.monotoneOn ⟨le_rfl, zero_le_one⟩ hu hu.1, h1.monotoneOn hu ⟨zero_le_one, le_rfl⟩ hu.2⟩
  have g3 : ∀ u ∈ Icc (0:ℝ) 1, g (κ u) = u := fun u hu => h1.injOn (g1 _ (hm u hu)) hu (g2 _ (hm u hu))
  have g4 : StrictMonoOn g (Icc 0 A) := fun a ha b hb hab => (h1.lt_iff_lt (g1 a ha) (g1 b hb)).1 (by rw [g2 a ha, g2 b hb]; exact hab)
  refine ⟨g, g1, ?_, g4, g2, g3⟩
  rw [continuousOn_iff_continuous_domRestrict]
  let k : Icc 0 A → unitInterval := fun t => ⟨g t, g1 t t.2⟩
  have hk : Monotone k := fun s t h => g4.monotoneOn s.2 t.2 h
  have hk' : Function.Surjective k := fun v => ⟨⟨κ v, hm v v.2⟩, Subtype.ext (g3 v v.2)⟩
  exact continuous_subtype_val.comp (hk.continuous_of_surjective hk')

/-- **The past in spherical area.** -/
theorem tour {c : Curve} {z : SeedList} (hz : DenseRange z) (h : c.cellFilling z) {T : ℝ} (hT : T ∈ unitInterval) {S : ℝ → ℂ} {x₀ : ℝ}
    (hq : ContinuousOn (estp S) (Icc 0 1)) (hn : ∀ s t : ℝ, s < t → ∃ w ∈ Icc s t, phy S w ≠ phy S s)
    (e : c.part 0 T = Curve.ofFun fun u => estp S (Real.sigmoid x₀ * u)) :
    0 < (c.part 0 T).sTime 1 ∧ Continuous (c.part 0 T).sPath ∧ (c.part 0 T).sPath 0 = pole ∧ ∃ τ : ℝ → ℝ,
      StrictMonoOn τ (Ioc 0 ((c.part 0 T).sTime 1)) ∧ ContinuousOn τ (Ioc 0 ((c.part 0 T).sTime 1)) ∧ τ ((c.part 0 T).sTime 1) = x₀ ∧
      τ '' Ioc 0 ((c.part 0 T).sTime 1) = Iic x₀ ∧ ∀ a ∈ Ioc 0 ((c.part 0 T).sTime 1), (c.part 0 T).sPath a = phy S (τ a) := by
  set b := c.part 0 T with hb
  set β := Real.sigmoid x₀ with hβ
  have hβ' : β ∈ Ioo (0:ℝ) 1 := sig_mem x₀
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmβ : MapsTo (fun u : ℝ => β * u) (Icc 0 1) (Icc 0 1) := fun u hu => ⟨mul_nonneg hβ'.1.le hu.1, (mul_le_of_le_one_right hβ'.1.le hu.2).trans hβ'.2.le⟩
  obtain ⟨χ, hχ⟩ := N62_7Fin.exists_clocked (F := fun u => estp S (β * u)) (hq.comp (by fun_prop) hmβ)
  have hβu : ∀ u ∈ Ioc (0:ℝ) 1, β * u ∈ Ioo (0:ℝ) 1 := fun u hu => ⟨mul_pos hβ'.1 hu.1, (mul_le_of_le_one_right hβ'.1.le hu.2).trans_lt hβ'.2⟩
  have hs : StrictMonoOn χ (Icc 0 1) := hχ.strict fun u v hu huv hv => by
    by_contra hc
    push Not at hc
    set m := (u + v) / 2 with hm
    have m1 : m ∈ Ioc (0:ℝ) 1 := ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩
    have v1 : v ∈ Ioc (0:ℝ) 1 := ⟨by linarith, hv⟩
    have h5 : lt (β * m) < lt (β * v) := N29_5Fin.lt_strictMono (hβu m m1) (hβu v v1) (by have := hβ'.1; rw [hm]; nlinarith)
    obtain ⟨w, hw, h6⟩ := hn _ _ h5
    have key : ∀ w ∈ Icc (lt (β * m)) (lt (β * v)), phy S w = estp S (β * u) := fun w hw => by
      have w1 : β * m ≤ Real.sigmoid w := by rw [← sig_lt (hβu m m1)]; exact Real.sigmoid_le hw.1
      have w2 : Real.sigmoid w ≤ β * v := by rw [← sig_lt (hβu v v1)]; exact Real.sigmoid_le hw.2
      have h7 := hc (Real.sigmoid w / β) ⟨by rw [le_div_iff₀ hβ'.1]; have := hβ'.1; rw [hm] at w1; nlinarith, by rw [div_le_iff₀ hβ'.1]; linarith⟩
      rw [mul_div_cancel₀ _ hβ'.1.ne', estp_sig] at h7; exact h7
    exact h6 ((key w hw).trans (key _ ⟨le_rfl, h5.le⟩).symm)
  have hrun : ∀ u ∈ Icc (0:ℝ) 1, b.run (χ u) = estp S (β * u) := fun u hu => by rw [e]; exact hχ.run u hu
  have hT0 : 0 < T := by
    refine lt_of_le_of_ne hT.1 fun e0 => ?_
    have h5 := hrun 1 i1
    have h6 := hrun 0 i0
    rw [hb, cut_run hT (hχ.maps i1), ← e0, zero_mul, mul_one, hβ, estp_sig] at h5
    rw [hb, cut_run hT (hχ.maps i0), ← e0, zero_mul, mul_zero, estp_zero] at h6
    rw [h6] at h5; exact OnePoint.infty_ne_coe _ h5
  have hA : ∀ v ∈ Icc (0:ℝ) 1, b.sTime v = ar c (T * v) := fun v hv => cut_sTime hT hv
  have hTv : ∀ v ∈ Icc (0:ℝ) 1, T * v ∈ unitInterval := fun v hv => ⟨mul_nonneg hT.1 hv.1, (mul_le_of_le_one_right hT.1 hv.2).trans hT.2⟩
  have hsp : ∀ v ∈ Icc (0:ℝ) 1, b.sPath (ar c (T * v)) = b.run v := fun v hv => by
    have h5 : ar c (T * v) ≤ ar c T := (ar_strict h).monotoneOn (hTv v hv) hT (mul_le_of_le_one_right hT.1 hv.2)
    rw [hb, past_sPath h hT, min_eq_left h5, ← sTime_eq c (hTv v hv), sPath_at h (hTv v hv), cut_run hT hv]
  have hcs : Continuous b.sPath := by
    have h5 := (areaStep c z hz h).2.2.1
    have h6 : b.sPath = fun x => c.sPath (min x (ar c T)) := funext fun x => past_sPath h hT x
    rw [h6]; exact h5.comp (continuous_id.min continuous_const)
  -- the area as a function of the parameter
  set κ : ℝ → ℝ := fun u => ar c (T * χ u) with hκ
  have k1 : StrictMonoOn κ (Icc 0 1) := fun u hu v hv huv =>
    ar_strict h (hTv _ (hχ.maps hu)) (hTv _ (hχ.maps hv)) (mul_lt_mul_of_pos_left (hs hu hv huv) hT0)
  have hχc : ContinuousOn χ (Icc 0 1) := hχ.toClk.cont
  have k2 : ContinuousOn κ (Icc 0 1) := (ar_cont c).comp (continuousOn_const.mul hχc) fun u hu => hTv _ (hχ.maps hu)
  have k3 : κ 0 = 0 := by simp only [hκ]; rw [hχ.toClk.zero, mul_zero, ar_zero h]
  have k4 : κ 1 = b.sTime 1 := by simp only [hκ]; rw [hχ.toClk.one, hA 1 i1]
  set A := b.sTime 1 with hAd
  have hA0 : 0 < A := by rw [← k4, ← k3]; exact k1 i0 i1 one_pos
  obtain ⟨g, g1, g2, g3, g4, g5⟩ := inv_fun k1 k2 k3 k4
  have hg0 : g 0 = 0 := by have := g5 0 i0; rwa [k3] at this
  have hgA : g A = 1 := by have := g5 1 i1; rwa [k4] at this
  have hI : Ioc 0 A ⊆ Icc 0 A := Ioc_subset_Icc_self
  have hgp : ∀ a ∈ Ioc 0 A, g a ∈ Ioc (0:ℝ) 1 := fun a ha => ⟨by rw [← hg0]; exact g3 ⟨le_rfl, hA0.le⟩ (hI ha) ha.1, (g1 (hI ha)).2⟩
  have hval : ∀ a ∈ Icc 0 A, b.sPath a = estp S (β * g a) := fun a ha => by
    rw [← hrun _ (g1 ha), ← hsp _ (hχ.maps (g1 ha))]
    congr 1; exact (g4 a ha).symm
  refine ⟨hA0, hcs, ?_, fun a => lt (β * g a), fun a ha a' ha' haa => ?_, ?_, ?_, ?_, fun a ha => ?_⟩
  · rw [hval 0 ⟨le_rfl, hA0.le⟩, hg0, mul_zero, estp_zero]
  · exact N29_5Fin.lt_strictMono (hβu _ (hgp a ha)) (hβu _ (hgp a' ha')) (mul_lt_mul_of_pos_left (g3 (hI ha) (hI ha') haa) hβ'.1)
  · exact N29_5Fin.continuousOn_lt.comp (continuousOn_const.mul (g2.mono hI)) fun a ha => hβu _ (hgp a ha)
  · simp only [hgA, mul_one, hβ, lt_sig]
  · ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      show lt (β * g a) ≤ x₀
      rw [← lt_sig x₀]
      exact N29_5Fin.lt_strictMono.monotoneOn (hβu _ (hgp a ha)) hβ' (mul_le_of_le_one_right hβ'.1.le (hgp a ha).2)
    · intro hy
      have h5 : Real.sigmoid y / β ∈ Ioc (0:ℝ) 1 := ⟨div_pos (sig_mem y).1 hβ'.1, by rw [div_le_one hβ'.1]; exact Real.sigmoid_le hy⟩
      have h6 : κ (Real.sigmoid y / β) ∈ Ioc 0 A := by
        rw [← k3, ← k4]
        exact ⟨k1 i0 (Ioc_subset_Icc_self h5) h5.1, k1.monotoneOn (Ioc_subset_Icc_self h5) i1 h5.2⟩
      refine ⟨_, h6, ?_⟩
      show lt (β * g (κ _)) = y
      rw [g5 _ (Ioc_subset_Icc_self h5), mul_div_cancel₀ _ hβ'.1.ne', lt_sig]
  · show b.sPath a = phy S (lt (β * g a))
    rw [hval a (hI ha), ← estp_sig, sig_lt (hβu _ (hgp a ha))]

end IGBlueprint.Lib.N53_3Fin.Me
