import IGBlueprint.Lib.N78_MwaPth
import IGBlueprint.Lib.N47_2FinPasClk

/-!
# Node 78.1, `GlueStep`: the curve of an injective path, and the ends of the two walls

`exists_curve`: the curve of an injective path, with its clock. `wall_ends`: the ends of the two neighbours are on the two walls.
`arc_symm`: an arc of `g` on `f` contains an arc of `f`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mwa
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1RulHld IGBlueprint.Lib.N79_1RulPas
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

attribute [-instance] IGBlueprint.curveTopology

/-- The curve `B` runs through the path `β` with the clock `τ`. -/
structure Runs (B : Curve) (β : ℝ → Sph) (T : ℝ) (τ : ℝ → ℝ) : Prop where
  mono : StrictMonoOn τ (Icc 0 T)
  maps : MapsTo τ (Icc 0 T) (Icc 0 1)
  surj : SurjOn τ (Icc 0 T) (Icc 0 1)
  zero : τ 0 = 0
  top : τ T = 1
  run : ∀ t ∈ Icc 0 T, B.run (τ t) = β t
  simple : B.Simple
  part : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → B.part (τ a) (τ b) = Curve.ofFun fun x => β (a + (b - a) * x)

theorem exists_curve {β : ℝ → Sph} {T : ℝ} (hT : 0 < T) (hc : ContinuousOn β (Icc 0 T)) (hi : InjOn β (Icc 0 T)) : ∃ B τ, Runs B β T τ := by
  have m : ∀ u ∈ Icc (0 : ℝ) 1, T * u ∈ Icc 0 T := fun u hu => ⟨mul_nonneg hT.le hu.1, mul_le_of_le_one_right hT.le hu.2⟩
  have m' : ∀ t ∈ Icc 0 T, t / T ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩
  have Fc : ContinuousOn (fun u => β (T * u)) (Icc 0 1) := hc.comp (by fun_prop) m
  have Fi : InjOn (fun u => β (T * u)) (Icc 0 1) := fun u hu v hv h => mul_left_cancel₀ hT.ne' (hi (m u hu) (m v hv) h)
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked Fc
  have hs : StrictMonoOn φ (Icc 0 1) := hφ.strict fun u v hu huv hv => ⟨v, right_mem_Icc.2 huv.le, fun h =>
    huv.ne' (Fi ⟨hu.trans huv.le, hv⟩ ⟨hu, huv.le.trans hv⟩ h)⟩
  have hr : ∀ t ∈ Icc 0 T, (Curve.ofFun fun u => β (T * u)).run (φ (t / T)) = β t := fun t ht => by
    rw [hφ.run _ (m' t ht), mul_div_cancel₀ _ hT.ne']
  refine ⟨Curve.ofFun fun u => β (T * u), fun t => φ (t / T), fun x hx y hy h => hs (m' x hx) (m' y hy) (div_lt_div_of_pos_right h hT),
    fun t ht => hφ.maps (m' t ht), fun v hv => ?_, by simp [hφ.toClk.zero], by simp [div_self hT.ne', hφ.toClk.one], hr, ?_, fun a b ha hab hb => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := hφ.surj hv
    exact ⟨T * u, m u hu, by simp only [mul_div_cancel_left₀ _ hT.ne']⟩
  · exact hφ.simple Fi
  · have ha' := m' a ⟨ha, hab.trans hb⟩
    have hb' := m' b ⟨ha.trans hab, hb⟩
    have sub : Icc (a / T) (b / T) ⊆ Icc 0 1 := Icc_subset_Icc ha'.1 hb'.2
    have h := N47_2Fin.part_of (d := Curve.ofFun fun u => β (T * u)) (G := fun u => β (T * u)) (σ := φ) (div_le_div_of_nonneg_right hab hT.le)
      (hφ.toClk.cont.mono sub) (hφ.mono.mono sub) (fun t ht => hφ.run t (sub ht))
    rw [h]
    congr 1
    funext x
    congr 1
    field_simp

/-- An arc of `g` on the line `f` contains an arc of `f`. -/
theorem arc_symm {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) {s t : ℝ} (hst : s < t) (hsub : g '' Icc s t ⊆ range f) :
    ∃ s' t', s' < t' ∧ f '' Icc s' t' ⊆ g '' Icc s t := by
  let R := Function.invFun f ∘ g
  have hR : ∀ u ∈ Icc s t, f (R u) = g u := fun u hu => Function.invFun_eq (hsub (mem_image_of_mem _ hu))
  have hRc : ContinuousOn R (Icc s t) :=
    (N29_1.continuousOn_time hf).comp hg.cont.continuousOn fun u hu => hsub (mem_image_of_mem _ hu)
  have ms : s ∈ Icc s t := ⟨le_rfl, hst.le⟩
  have mt : t ∈ Icc s t := ⟨hst.le, le_rfl⟩
  have hne : R s ≠ R t := fun e => hst.ne (hg.inj (by rw [← hR s ms, ← hR t mt, e]))
  refine ⟨min (R s) (R t), max (R s) (R t), min_lt_max.2 hne, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have h1 := intermediate_value_uIcc (f := R) (a := s) (b := t) (by rwa [uIcc_of_le hst.le])
  obtain ⟨u, hu, rfl⟩ := h1 hv
  rw [uIcc_of_le hst.le] at hu
  exact ⟨u, hu, (hR u hu).symm⟩

variable {I : AnnularCut} {A X : Curve} {s : Bool}

/-- A point of a copy of the held line at or behind the outer edge has the height of the end. -/
theorem copy_right {e M Y : ℝ} (P : Arm A e M Y) (j : ℤ) {z : ℂ} (hz : z ∈ range (deck j ∘ ext A)) (h : M ≤ z.re) : z.im = Y + fullTurn * j := by
  obtain ⟨t, rfl⟩ := hz
  have h1 : (deck j (ext A t)).re = (ext A t).re := by simp [deck]
  have h2 : (deck j (ext A t)).im = (ext A t).im + fullTurn * j := by simp [deck]
  show (deck j (ext A t)).im = _
  have h : M ≤ (deck j (ext A t)).re := h
  rw [h1] at h
  have ht : 1 ≤ t := not_lt.1 fun h3 => absurd (P.re_lt h3) (not_lt.2 h)
  rw [h2, P.ext_right ht]
  simp

/-- **The ends of the two neighbours are on the two walls.** -/
theorem wall_ends (hI : I.marked) (hs : I.separated) (o : I.ordered (if s then (A, X) else (X, A))) :
    pt (((I.modulus : ℝ) : ℂ) + (((value A.finish).im + fullTurn * ((if s then 0 else -1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) ∈ (I.pieces A s).1.trace ∧
    pt (((I.modulus : ℝ) : ℂ) + (((value A.finish).im + fullTurn * ((if s then 1 else 0 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) ∈ (I.pieces A s).2.trace := by
  have key : ∀ {C C' : Curve} {f g : ℝ → ℂ} {e e' s₀ s₀' H Y Y' : ℝ}, N79_1RulHld.Frame I C C' f g e e' s₀ s₀' H Y Y' →
      pt (((I.modulus : ℝ) : ℂ) + (Y : ℂ) * Complex.I) ∈ C.trace ∧ pt (((I.modulus : ℝ) : ℂ) + (Y' : ℂ) * Complex.I) ∈ C'.trace := by
    intro C C' f g e e' s₀ s₀' H Y Y' F
    have hm := F.X.wide
    constructor
    · refine (F.B.mem _).2 ⟨⟨2 - s₀, ?_⟩, by simp [hm.le]⟩
      rw [dev_right F.X.D.re0 (by linarith [F.X.s1]), F.X.right _ (by linarith)]
      congr 2; ring
    · refine (F.C.mem _).2 ⟨⟨2 - s₀', ?_⟩, by simp [hm.le]⟩
      rw [dev_right F.X.D'.re0 (by linarith [F.X.s1']), F.X.right' _ (by linarith)]
      congr 2; ring
  have ht := tame_of hI hs o
  have PA := (held_arm hI o).2.2.2.2.2
  cases s
  · obtain ⟨s₀, s₀', F, -⟩ := full_second hs PA ht
    have := key F
    simpa using this
  · have := key (frame_first hs PA ht)
    simpa using this

end IGBlueprint.Lib.N78_Mwa
