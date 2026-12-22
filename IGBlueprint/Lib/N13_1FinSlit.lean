import IGBlueprint.Lib.N13_1FinRevExt
import IGBlueprint.Lib.N9_4FinMob

/-!
# Node 13.1: slit charts

`Stub a`: `a` is a simple curve from `0` into the half-plane. `Slit a h r`: `h` is a chord chart of the
half-plane slit by `a`, from the tip of `a` to `∞`; `r s m` is the distance from `0` of the preimage of the
real point `s.sign * m` on the ray `s`. `exists_slit`: every stub has a slit chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint
open QuantumZipper (Hbar)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_value pole_mem pt_zero_mem)
open IGBlueprint.Lib.N9_4Fin (mem_shut)

theorem pt_injective : Function.Injective pt := OnePoint.coe_injective

/-- A simple curve from `0` into the half-plane. -/
structure Stub (a : Curve) : Prop where
  simple : a.Simple
  start : a.start = pt 0
  sub : a.run '' Ioc 0 1 ⊆ half

theorem sign_ne (s : Side) : s.sign ≠ 0 := by cases s <;> norm_num [Side.sign]

theorem sign_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]

theorem sign_mul_cancel (s : Side) (x : ℝ) : s.sign * (s.sign * x) = x := by rw [← mul_assoc, sign_sq, one_mul]

theorem sign_opp (s : Side) : s.opp.sign = -s.sign := by cases s <;> norm_num [Side.sign, Side.opp]

/-- A chart of the half-plane slit by `a`, with the places of the real points. -/
structure Slit (a : Curve) (h : SphereMap) (r : Side → ℝ → ℝ) : Prop where
  chart : ChordChart h (half \ a.trace) a.finish pole
  pol : ∀ p ∈ closure half, h p = pole → p = pole
  tip : ∀ p ∈ closure half, h p = a.finish → p = pt 0
  pos : ∀ s m, 0 ≤ m → 0 < r s m
  mono : ∀ s, StrictMonoOn (r s) (Ici 0)
  val : ∀ s m, 0 ≤ m → h (realPt (s.sign * r s m)) = realPt (s.sign * m)
  bank : ∀ s x, 0 < x → x < r s 0 → h (realPt (s.sign * x)) ∈ a.run '' Ioo 0 1
  all : ∀ s x, r s 0 ≤ x → ∃ m, 0 ≤ m ∧ x = r s m

section Plane

variable {γ : ℝ → ℂ} {F : ℂ → ℂ} {A B : ℝ}

/-- The places on one side. -/
theorem Ext.loc (h : Ext γ F A B) (s : Side) : ∃ r : ℝ → ℝ, (∀ m, 0 ≤ m → 0 < r m) ∧ StrictMonoOn r (Ici 0) ∧
    (∀ m, 0 ≤ m → F ((s.sign * r m : ℝ) : ℂ) = ((s.sign * m : ℝ) : ℂ)) ∧
    (∀ x : ℝ, r 0 ≤ x → ∃ m, 0 ≤ m ∧ x = r m) ∧ s.sign * r 0 = s.select A B := by
  obtain ⟨C, hC0, hCs, hCF, hout, hlim⟩ : ∃ C : ℝ, 0 < C ∧ s.sign * C = s.select A B ∧
      F ((s.sign * C : ℝ) : ℂ) = 0 ∧
      (∀ x : ℝ, C < x → (F ((s.sign * x : ℝ) : ℂ)).im = 0 ∧ 0 < s.sign * (F ((s.sign * x : ℝ) : ℂ)).re) ∧
      Tendsto (fun x : ℝ => s.sign * (F ((s.sign * x : ℝ) : ℂ)).re) atTop atTop := by
    cases s
    · refine ⟨-A, neg_pos.2 h.neg, by simp [Side.sign, Side.select], by simpa [Side.sign] using h.left,
        fun x hx => ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := h.low (-x) (by linarith)
        have e : ((Side.left.sign * x : ℝ) : ℂ) = ((-x : ℝ) : ℂ) := by simp [Side.sign]
        rw [e]
        exact ⟨h1, by simpa [Side.sign] using h2⟩
      · have h1 := tendsto_neg_atBot_atTop.comp (h.bot.comp tendsto_neg_atTop_atBot)
        refine h1.congr fun x => ?_
        simp [Side.sign]
    · refine ⟨B, h.pos, by simp [Side.sign, Side.select], by simpa [Side.sign] using h.right,
        fun x hx => ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := h.high x hx
        exact ⟨by simpa [Side.sign] using h1, by simpa [Side.sign] using h2⟩
      · refine h.top.congr fun x => ?_
        simp [Side.sign]
  set φ : ℝ → ℝ := fun x => s.sign * (F ((s.sign * x : ℝ) : ℂ)).re with hφ
  have hφc : Continuous φ := by
    have h1 : Continuous fun x : ℝ => F ((s.sign * x : ℝ) : ℂ) :=
      h.cont.comp_continuous (by fun_prop) fun x => by simp [Hbar]
    exact continuous_const.mul (Complex.continuous_re.comp h1)
  have hφC : φ C = 0 := by simp only [hφ]; rw [hCF]; simp
  have hval : ∀ x, C ≤ x → F ((s.sign * x : ℝ) : ℂ) = ((s.sign * φ x : ℝ) : ℂ) := by
    intro x hx
    rcases hx.eq_or_lt with rfl | hx
    · rw [hφC, hCF]; simp
    · simp only [hφ]
      rw [sign_mul_cancel]
      exact Complex.ext (by simp) (by rw [(hout x hx).1]; simp)
  have hinj : ∀ x y, C ≤ x → C ≤ y → φ x = φ y → x = y := by
    have key : ∀ x y, C ≤ x → C ≤ y → φ x = φ y → φ x ≠ 0 → x = y := by
      intro x y hx hy e hn
      have h1 := h.injO ((s.sign * φ x : ℝ) : ℂ) (Complex.ofReal_im _)
        (by exact_mod_cast mul_ne_zero (sign_ne s) hn) _ _ (hval x hx) (by rw [hval y hy, e])
      exact mul_left_cancel₀ (sign_ne s) h1
    have hz : ∀ x, C ≤ x → φ x = 0 → x = C := by
      intro x hx e
      rcases hx.eq_or_lt with h1 | h1
      · exact h1.symm
      · exact absurd e (hout x h1).2.ne'
    intro x y hx hy e
    by_cases hn : φ x = 0
    · rw [hz x hx hn, hz y hy (e ▸ hn)]
    · exact key x y hx hy e hn
  have hsurj : ∀ m, 0 ≤ m → ∃ x, C ≤ x ∧ φ x = m := by
    intro m hm
    obtain ⟨y, hy1, hy2⟩ := ((hlim.eventually (eventually_ge_atTop m)).and (eventually_ge_atTop C)).exists
    obtain ⟨x, hx, e⟩ := intermediate_value_Icc hy2 hφc.continuousOn ⟨by rw [hφC]; exact hm, hy1⟩
    exact ⟨x, hx.1, e⟩
  choose! r hr1 hr2 using hsurj
  have hr0 : r 0 = C := hinj _ _ (hr1 0 le_rfl) le_rfl (by rw [hr2 0 le_rfl, hφC])
  refine ⟨r, fun m hm => hC0.trans_le (hr1 m hm), ?_, fun m hm => ?_, ?_, by rw [hr0, hCs]⟩
  · intro m hm m' hm' hlt
    by_contra hn
    rw [not_lt] at hn
    obtain ⟨y, hy, e⟩ := intermediate_value_Icc (hr1 m' hm') hφc.continuousOn
      (show m ∈ Icc (φ C) (φ (r m')) from ⟨by rw [hφC]; exact hm, by rw [hr2 m' hm']; exact hlt.le⟩)
    have h1 := hinj y (r m) hy.1 (hr1 m hm) (by rw [e, hr2 m hm])
    have h2 : r m = r m' := le_antisymm (h1 ▸ hy.2) hn
    have h3 := hr2 m hm
    rw [h2, hr2 m' hm'] at h3
    exact hlt.ne' h3
  · rw [hval _ (hr1 m hm), hr2 m hm]
  · intro x hx
    rw [hr0] at hx
    have h1 : 0 ≤ φ x := by
      rcases hx.eq_or_lt with h1 | h1
      · rw [← h1, hφC]
      · exact (hout x h1).2.le
    exact ⟨φ x, h1, hinj _ _ hx (hr1 _ h1) (hr2 _ h1).symm⟩

/-- The map of the sphere given by a map of the plane. -/
theorem lift_cont (hc : ContinuousOn F Hbar) (hi : Tendsto F (cobounded ℂ ⊓ 𝓟 Hbar) (cobounded ℂ)) :
    ContinuousOn (atInfinity F) (closure half) := by
  have hsub : closure half ⊆ insert pole (pt '' Hbar) := fun p hp => by
    rcases N1_1.mem_cl_cases hp with h | ⟨z, hz, h⟩
    · exact .inl h
    · exact .inr ⟨z, hz, h.symm⟩
  refine ContinuousOn.mono ?_ hsub
  intro p hp
  rcases hp with rfl | ⟨z, hz, rfl⟩
  · show Tendsto (atInfinity F) (𝓝[insert pole (pt '' Hbar)] pole) (𝓝 pole)
    rw [nhdsWithin_insert, tendsto_sup]
    refine ⟨tendsto_pure_nhds _ _, ?_⟩
    have h1 : 𝓝[pt '' Hbar] pole ≤ map pt (cobounded ℂ ⊓ 𝓟 Hbar) := by
      have h2 : 𝓝[≠] pole = map pt (cobounded ℂ) := by
        rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact]
        exact OnePoint.nhdsNE_infty_eq
      have h3 : 𝓝[pt '' Hbar] pole = 𝓝[≠] pole ⊓ 𝓟 (pt '' Hbar) := by
        unfold nhdsWithin
        rw [inf_assoc, inf_principal]
        congr 2
        refine (inter_eq_right.2 ?_).symm
        rintro _ ⟨w, -, rfl⟩
        exact OnePoint.coe_ne_infty _
      rw [h3, h2, Filter.map_inf pt_injective, map_principal]
    refine Tendsto.mono_left ?_ h1
    rw [tendsto_map'_iff]
    have h4 : Tendsto pt (cobounded ℂ) (𝓝 pole) := by
      rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact]
      exact OnePoint.tendsto_coe_infty
    exact h4.comp hi
  · have h1 : 𝓝[insert pole (pt '' Hbar)] (pt z) = map pt (𝓝[Hbar] z) := by
      have h2 : 𝓝 (pt z) = map pt (𝓝 z) := OnePoint.nhds_coe_eq z
      unfold nhdsWithin
      rw [h2, Filter.map_inf pt_injective, map_principal]
      refine le_antisymm (le_inf inf_le_left ?_) (inf_le_inf_left _ (principal_mono.2 (subset_insert _ _)))
      rw [le_principal_iff, mem_inf_principal]
      filter_upwards [image_mem_map (m := pt) (univ_mem : univ ∈ 𝓝 z)] with q hq hq'
      rcases hq' with rfl | h
      · obtain ⟨w, -, hw⟩ := hq
        exact absurd hw (OnePoint.coe_ne_infty _)
      · exact h
    show Tendsto (atInfinity F) (𝓝[insert pole (pt '' Hbar)] (pt z)) (𝓝 (pt (F z)))
    rw [h1, tendsto_map'_iff]
    exact (OnePoint.continuous_coe.tendsto (F z)).comp (hc z hz)

end Plane

namespace Stub

variable {a : Curve}

theorem closed (a : Curve) : IsClosed a.trace :=
  (isCompact_Icc.image (N17_2Window.continuous_run a)).isClosed

theorem ne_pole (ha : Stub a) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : a.run u ≠ pole := by
  rcases hu.1.eq_or_lt with h | h
  · rw [← h]
    intro e
    exact OnePoint.coe_ne_infty 0 (ha.start.symm.trans e)
  · obtain ⟨z, -, hz⟩ := ha.sub ⟨u, ⟨h, hu.2⟩, rfl⟩
    rw [← hz]
    exact OnePoint.coe_ne_infty z

theorem pt_val (ha : Stub a) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : pt (value (a.run u)) = a.run u :=
  pt_value (ha.ne_pole hu)

theorem trace_eq (ha : Stub a) : a.trace = insert (pt 0) (a.run '' Ioc 0 1) := by
  have h : (unitInterval : Set ℝ) = insert 0 (Ioc 0 1) := by
    ext u; constructor
    · rintro ⟨h0, h1⟩
      rcases h0.eq_or_lt with e | e
      · exact .inl e.symm
      · exact .inr ⟨e, h1⟩
    · rintro (rfl | ⟨h0, h1⟩)
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨h0.le, h1⟩
  show a.run '' unitInterval = _
  rw [h, image_insert_eq]
  exact congrArg (fun p => insert p (a.run '' Ioc 0 1)) ha.start

theorem zero_nmem : pt 0 ∉ half := fun h => by
  have := mem_half.1 h
  simp at this

theorem diff_eq (ha : Stub a) : half \ a.trace = pt '' (H \ (fun u => value (a.run u)) '' Ioc 0 1) := by
  rw [ha.trace_eq]
  ext p; constructor
  · rintro ⟨⟨z, hz, rfl⟩, hn⟩
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    rintro ⟨u, hu, e⟩
    refine hn (.inr ⟨u, hu, ?_⟩)
    rw [← ha.pt_val ⟨hu.1.le, hu.2⟩]
    exact congrArg pt e
  · rintro ⟨z, ⟨hz, hn⟩, rfl⟩
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    rintro (h | ⟨u, hu, e⟩)
    · exact zero_nmem (h ▸ ⟨z, hz, rfl⟩)
    · exact hn ⟨u, hu, by show value (a.run u) = z; rw [e]; rfl⟩

theorem finish_mem (ha : Stub a) : a.finish ∈ half := ha.sub ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩

theorem trace_shut (ha : Stub a) : a.trace ⊆ closure half := by
  rw [ha.trace_eq]
  exact insert_subset pt_zero_mem (ha.sub.trans subset_closure)

end Stub

theorem realPt_mem (x : ℝ) : realPt x ∈ closure half := mem_shut.2 (by simp)

theorem shut_cases {p : Sph} (hp : p ∈ closure half) :
    p = pole ∨ p ∈ half ∨ p = pt 0 ∨ ∃ (s : Side) (x : ℝ), 0 < x ∧ p = realPt (s.sign * x) := by
  rcases N1_1.mem_cl_cases hp with h | ⟨z, hz, rfl⟩
  · exact .inl h
  · rcases hz.eq_or_lt with h | h
    · have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h])
      rcases lt_trichotomy z.re 0 with h1 | h1 | h1
      · refine .inr (.inr (.inr ⟨.left, -z.re, by linarith, ?_⟩))
        rw [e]; simp [realPt, Side.sign]
      · exact .inr (.inr (.inl (by rw [e, h1]; simp)))
      · refine .inr (.inr (.inr ⟨.right, z.re, h1, ?_⟩))
        rw [e]; simp [realPt, Side.sign]
    · exact .inr (.inl ⟨z, h, rfl⟩)

/-- **Every stub has a slit chart.** -/
theorem exists_slit {a : Curve} (ha : Stub a) : ∃ h r, Slit a h r := by
  set γ : ℝ → ℂ := fun u => value (a.run u) with hγ
  have hc : ContinuousOn γ (Icc 0 1) := by
    intro u hu
    have h1 : Tendsto a.run (𝓝[Icc 0 1] u) (𝓝 (pt (γ u))) := by
      rw [ha.pt_val hu]
      exact ((N17_2Window.continuous_run a).tendsto u).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun v => pt (γ v)) (𝓝[Icc 0 1] u) (𝓝 (pt (γ u))) :=
      h1.congr' (by filter_upwards [self_mem_nhdsWithin] with v hv using (ha.pt_val hv).symm)
    exact OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 h2
  have hi : InjOn γ (Icc 0 1) := fun u hu v hv e => by
    refine ha.simple hu hv ?_
    rw [← ha.pt_val hu, ← ha.pt_val hv]
    exact congrArg pt e
  have h0 : γ 0 = 0 := by
    show value a.start = 0
    rw [ha.start]; rfl
  have hH : ∀ u ∈ Ioc (0 : ℝ) 1, γ u ∈ H := fun u hu => by
    have := ha.sub ⟨u, hu, rfl⟩
    rw [← ha.pt_val ⟨hu.1.le, hu.2⟩] at this
    exact mem_half.1 this
  obtain ⟨F, A, B, h⟩ := exists_ext hc hi h0 hH
  choose r hr1 hr2 hr3 hr4 hr5 using h.loc
  set f := atInfinity F with hf
  have hfp : ∀ z, f (pt z) = pt (F z) := fun _ => rfl
  have hfi : f pole = pole := rfl
  have hcont : ContinuousOn f (closure half) := lift_cont h.cont h.inf
  have hbij : BijOn f half (half \ a.trace) := by
    rw [ha.diff_eq]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨F z, h.bij.mapsTo hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
      exact congrArg pt (h.bij.injOn hz hw (pt_injective e))
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨z, hz, e⟩ := h.bij.surjOn hw
      exact ⟨pt z, ⟨z, hz, rfl⟩, congrArg pt e⟩
  have hbank : ∀ s x, 0 < x → x < r s 0 → f (realPt (s.sign * x)) ∈ a.run '' Ioo 0 1 := by
    intro s x hx hxr
    have hAB : s.sign * x ∈ Ioo A B ∧ ((s.sign * x ∈ Icc A 0 ∧ (0 : ℝ) ∈ Icc A 0) ∨
        (s.sign * x ∈ Icc 0 B ∧ (0 : ℝ) ∈ Icc 0 B)) := by
      have h5 := hr5 s
      have hA := h.neg
      have hB := h.pos
      cases s <;> simp only [Side.sign, Side.select, ite_true, reduceCtorEq, ite_false, neg_mul, one_mul] at h5 ⊢
      · exact ⟨⟨by linarith, by linarith⟩, .inl ⟨⟨by linarith, by linarith⟩, hA.le, le_rfl⟩⟩
      · exact ⟨⟨by linarith, by linarith⟩, .inr ⟨⟨by linarith, by linarith⟩, le_rfl, hB.le⟩⟩
    obtain ⟨u, hu, e⟩ := h.mid _ hAB.1
    refine ⟨u, ⟨hu.1, hu.2.lt_of_ne ?_⟩, ?_⟩
    · rintro rfl
      have e' : F ((s.sign * x : ℝ) : ℂ) = F ((0 : ℝ) : ℂ) := by
        rw [← e]; simpa using h.tip.symm
      have hz : s.sign * x = 0 := by
        rcases hAB.2 with h1 | h1
        · exact h.injL h1.1 h1.2 e'
        · exact h.injR h1.1 h1.2 e'
      exact (mul_ne_zero (sign_ne s) hx.ne') hz
    · rw [← ha.pt_val ⟨hu.1.le, hu.2⟩]
      exact congrArg pt e
  have hreg : IsRegion (half \ a.trace) := by
    refine ⟨N1_1.isOpen_half.sdiff (Stub.closed a), ?_⟩
    rw [← hbij.image_eq]
    exact N1_2.isRegion_half.2.image f (hcont.mono subset_closure)
  have hall : ∀ s m, 0 ≤ m → f (realPt (s.sign * r s m)) = realPt (s.sign * m) := fun s m hm =>
    congrArg pt (hr3 s m hm)
  have hfin : ∀ (s : Side) (m : ℝ), realPt (s.sign * m) ≠ a.finish := fun s m e => by
    have h1 := ha.finish_mem
    rw [← e] at h1
    have := mem_half.1 h1
    simp at this
  refine ⟨f, r, ⟨⟨⟨N1_2.isRegion_half, hreg, hbij, hcont.mono subset_closure, ?_⟩, hcont⟩, ?_, hfi⟩,
    ?_, ?_, hr1, hr2, hall, hbank, hr4⟩
  · intro z hz _
    exact (h.diff z (mem_half.1 hz)).differentiableAt (N1_1.isOpen_H.mem_nhds (mem_half.1 hz))
  · show pt (F 0) = a.finish
    rw [h.tip]
    exact ha.pt_val ⟨zero_le_one, le_rfl⟩
  · intro p _ e
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z => exact absurd e (OnePoint.coe_ne_infty _)
  · intro p hp e
    rcases shut_cases hp with rfl | h1 | h1 | ⟨s, x, hx, rfl⟩
    · rw [hfi] at e
      exact absurd e.symm (ha.ne_pole ⟨zero_le_one, le_rfl⟩)
    · have h2 := (hbij.mapsTo h1).2
      rw [e] at h2
      exact absurd ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ h2
    · exact h1
    · exfalso
      rcases lt_or_ge x (r s 0) with h1 | h1
      · obtain ⟨u, hu, e'⟩ := hbank s x hx h1
        have h2 := ha.simple ⟨hu.1.le, hu.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e'.trans e)
        exact hu.2.ne h2
      · obtain ⟨m, hm, rfl⟩ := hr4 s x h1
        rw [hall s m hm] at e
        exact hfin s m e

end IGBlueprint.Lib.N13_1Fin
