import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N7_4DownFiber
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N4_1Mk
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Node 7.4: the upward exchange for a profile with two walls

* `UpExchangeAt k`: the exchange of one upward walk (the second field of the exchange interface).
* `exists_rayMap`: the boundary homeomorphism of a free incident pocket.
* `wall_inSide_comp_dil`, `wall_inSide_flip_comp_dil`, `physRemaining_inSide_pullback`: how walls
  move under composed pockets.
* `twoWallOrdCode`: a Borel code for the ordinary law of a two-wall profile.
* `twoSide_up_exchange`: the law of the middle curve given both upward walks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-! ### 1. The upward exchange statement -/

/-- The exchange of one upward walk, with `physRemaining` as the remaining wall. -/
def UpExchangeAt (k : ℝ) : Prop :=
  ∀ (p : Profile) (s : Side), p.valid → p.endsOK → p.required s →
    let u_rem := physRemaining s (p.wall s)
    ∀ (J_up : Measure (Curve × Curve)), IsProbabilityMeasure J_up →
      J_up.map Prod.fst = p.ordinaryLaw k →
      Given J_up Prod.fst Prod.snd (fun M => (bufferedWalks k s (p.wall s) M).map Prod.fst) →
      let qU := fun U : Curve => incident U s.opp.sign
      (∀ᵐ U ∂J_up.map Prod.snd,
        U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray ∧
        (u_rem U).valid ∧ (u_rem U).bottom = 0 ∧ (u_rem U).top = 0 ∧
        (∀ x : ℝ, 0 ≤ x → (u_rem U).val x ≤ 0) ∧
        ((∀ x : ℝ, 0 ≤ x → 0 ≤ (p.wall s).val x) → ∀ x : ℝ, 0 ≤ x → (u_rem U).val x = 0)) ∧
      Given J_up Prod.snd Prod.fst
        (fun U => inChart (qU U).chart ((p.afterUp s (qU U) (u_rem U)).ordinaryLaw k))

/-! ### 2. The boundary homeomorphism of a free pocket -/

theorem exchange_realPt_sign {s : Side} {r : ℝ} (hr : 0 < r) :
    exchange (realPt (s.sign * r)) = realPt (s.opp.sign * r⁻¹) := by
  have hne : ((s.sign * r : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (mul_ne_zero (N4_5G.sign_ne s) hr.ne')
  show exchange (pt ((s.sign * r : ℝ) : ℂ)) = pt ((s.opp.sign * r⁻¹ : ℝ) : ℂ)
  rw [N17_2Raw.exchange_pt hne]
  congr 1
  cases s <;> simp [Side.sign, Side.opp]

theorem sign_mul_mem_ray (s : Side) {r : ℝ} (hr : 0 < r) : s.sign * r ∈ s.ray := by
  show 0 < s.sign * (s.sign * r)
  rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hr

theorem abs_sign_mul (s : Side) {r : ℝ} (hr : 0 < r) : |s.sign * r| = r := by
  rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hr]

theorem sign_mul_abs {s : Side} {x : ℝ} (hx : x ∈ s.ray) : 0 < |x| ∧ s.sign * |x| = x := by
  have hx' : 0 < s.sign * x := hx
  rw [N14_1.abs_of_ray hx']
  exact ⟨hx', by rw [← mul_assoc, N4_5G.sign_sq, one_mul]⟩

theorem sign_mul_inj (s : Side) {x y : ℝ} (h : realPt (s.sign * x) = realPt (s.sign * y)) :
    x = y :=
  mul_left_cancel₀ (N4_5G.sign_ne s) (N4_5D.realPt_inj h)

/-- The chart of a free pocket acts on the free ray as a homeomorphism `b` with inverse `bi`,
and reading a wall in the pocket moves its positions by `bi`. -/
theorem exists_rayMap {s : Side} {M : Curve} (hM : FreeChord s M) :
    ∃ b bi : ℝ → ℝ,
      (∀ r : ℝ, 0 < r → 0 < b r ∧ 0 < bi r ∧ bi (b r) = r ∧ b (bi r) = r ∧
        ContinuousAt b r ∧ ContinuousAt bi r ∧
        (incident M s.sign).chart (realPt (s.sign * r)) = realPt (s.sign * b r)) ∧
      (∀ P : ℝ → Prop, (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), P r) →
        ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), P (b r)) ∧
      (∀ u : Wall, u.inSide (incident M s.sign) =
        ⟨u.bottom, u.steps.map fun m => (bi m.1, m.2)⟩) ∧
      (∀ u : Wall, u.valid → ∀ r : ℝ, 0 < r →
        (u.inSide (incident M s.sign)).val r = u.val (b r)) := by
  obtain ⟨-, hq, hqs, -, -, h0, h1, hbase, -⟩ := incident_side_of_free hM.1 hM.2.1 hM.2.2
  have hpole := incident_chart_pole hM.1 hM.2.1 hM.2.2
  obtain ⟨hat, -, hinv, hleft⟩ := atReal_realInv_props hq hqs hbase h0 h1
  have hd := atReal_abs_hasDerivAt_pos hq hqs hbase hpole
  let b : ℝ → ℝ := fun r => |(incident M s.sign).atReal (s.sign * r)|
  let bi : ℝ → ℝ := fun r => |(incident M s.sign).realInv (s.sign * r)|
  have hb : ∀ r : ℝ, 0 < r → 0 < b r ∧ s.sign * b r = (incident M s.sign).atReal (s.sign * r) :=
    fun r hr => sign_mul_abs (hat _ (sign_mul_mem_ray s hr)).1
  have hbi : ∀ r : ℝ, 0 < r →
      0 < bi r ∧ s.sign * bi r = (incident M s.sign).realInv (s.sign * r) :=
    fun r hr => sign_mul_abs (hinv _ (sign_mul_mem_ray s hr)).1
  have hl : ∀ r : ℝ, 0 < r → bi (b r) = r := fun r hr => by
    show |(incident M s.sign).realInv (s.sign * b r)| = r
    rw [(hb r hr).2, hleft _ (sign_mul_mem_ray s hr), abs_sign_mul s hr]
  have hr' : ∀ r : ℝ, 0 < r → b (bi r) = r := fun r hr => by
    show |(incident M s.sign).atReal (s.sign * bi r)| = r
    rw [(hbi r hr).2, (hinv _ (sign_mul_mem_ray s hr)).2, abs_sign_mul s hr]
  have hmono : StrictMonoOn b (Ioi (0 : ℝ)) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun x hx => (hd x hx).choose_spec.2.continuousAt.continuousWithinAt)
      fun x hx => by
        obtain ⟨d, hd0, hdx⟩ := hd x (interior_subset hx)
        have hdx' : HasDerivAt b d x := hdx
        rwa [hdx'.deriv]
  have hmonoi : StrictMonoOn bi (Ioi (0 : ℝ)) := fun x hx y hy hxy => by
    by_contra hle
    have h := hmono.monotoneOn (hbi y hy).1 (hbi x hx).1 (not_lt.1 hle)
    rw [hr' y hy, hr' x hx] at h
    exact absurd hxy (not_lt.2 h)
  refine ⟨b, bi, fun r hr => ⟨(hb r hr).1, (hbi r hr).1, hl r hr, hr' r hr,
    (hd r hr).choose_spec.2.continuousAt, ?_, ?_⟩, fun P hP => ?_, fun u => ?_, fun u hu r hr => ?_⟩
  · exact hmonoi.continuousAt_of_image_mem_nhds (Ioi_mem_nhds hr)
      (mem_of_superset (Ioi_mem_nhds (hbi r hr).1) fun x hx => ⟨b x, (hb x hx).1, hl x hx⟩)
  · rw [(hb r hr).2]; exact (hat _ (sign_mul_mem_ray s hr)).2
  · exact (ae_Ioi_comp_iff_of_hasDerivAt_pos (f := b) (g := bi) (fun x hx => (hb x hx).1)
      (fun x hx => (hbi x hx).1) hl hr' hd P).1 hP
  · show (⟨u.bottom, u.steps.map fun m => (|(incident M s.sign).realInv
      ((incident M s.sign).side.sign * m.1)|, m.2)⟩ : Wall) = _
    rw [hqs]
  · have h := inSide_val_of_free hu hM.1 hM.2.1 hM.2.2 _ (sign_mul_mem_ray s hr)
    rwa [abs_sign_mul s hr] at h

theorem mem_steps_pos {u : Wall} (hu : u.valid) {m : ℝ × ℝ} (hm : m ∈ u.steps) : 0 < m.1 := by
  obtain ⟨i, hi⟩ := List.get_of_mem hm
  rw [← hi]; exact hu.2 i

/-! ### 3. Walls read in composed pockets -/

/-- Reading a wall in two nested pockets, up to the dilation between the charts. -/
theorem wall_inSide_comp_dil {s : Side} {a : ℝ} {u : Wall} {C₁ M₁ M : Curve}
    (ha : 0 < a) (hu : u.valid) (hC : FreeChord s C₁) (hM₁ : FreeChord s M₁) (hM : FreeChord s M)
    (hchart : EqOn ((incident C₁ s.sign).chart ∘ (incident M₁ s.sign).chart)
      ((incident M s.sign).chart ∘ dilation a) (closure half)) :
    (u.inSide (incident C₁ s.sign)).inSide (incident M₁ s.sign) =
      (u.inSide (incident M s.sign)).dil a⁻¹ := by
  obtain ⟨b₁, i₁, h₁, -, e₁, -⟩ := exists_rayMap hC
  obtain ⟨b₂, i₂, h₂, -, e₂, -⟩ := exists_rayMap hM₁
  obtain ⟨b, i, h, -, e, -⟩ := exists_rayMap hM
  have key : ∀ r : ℝ, 0 < r → b₁ (b₂ r) = b (a * r) := fun r hr => by
    have h0 := hchart (N9_8.realPt_mem_closure_half (s.sign * r))
    simp only [Function.comp_apply] at h0
    rw [N61_1.dilation_realPt, show a * (s.sign * r) = s.sign * (a * r) by ring,
      (h (a * r) (mul_pos ha hr)).2.2.2.2.2.2, (h₂ r hr).2.2.2.2.2.2,
      (h₁ (b₂ r) (h₂ r hr).1).2.2.2.2.2.2] at h0
    exact sign_mul_inj s h0
  rw [e₂, e₁, e]
  show (⟨u.bottom, (u.steps.map fun m => (i₁ m.1, m.2)).map fun m => (i₂ m.1, m.2)⟩ : Wall) =
    ⟨u.bottom, (u.steps.map fun m => (i m.1, m.2)).map fun m => (a⁻¹ * m.1, m.2)⟩
  rw [List.map_map, List.map_map]
  refine congrArg (Wall.mk u.bottom) (List.map_congr_left fun m hm => Prod.ext ?_ rfl)
  show i₂ (i₁ m.1) = a⁻¹ * i m.1
  have hm0 := mem_steps_pos hu hm
  have hp1 := (h₁ m.1 hm0).2.1
  have hp2 := (h₂ (i₁ m.1) hp1).2.1
  have h0 := key _ hp2
  rw [(h₂ (i₁ m.1) hp1).2.2.2.1, (h₁ m.1 hm0).2.2.2.1] at h0
  have h2 : i m.1 = a * i₂ (i₁ m.1) := (congrArg i h0).trans (h _ (mul_pos ha hp2)).2.2.1
  rw [h2, inv_mul_cancel_left₀ ha.ne']

/-- Reading a flipped wall in the pocket conjugated by `exchange`. -/
theorem wall_inSide_flip_comp_dil {s : Side} {a : ℝ} {u : Wall} {C N₁ N₂ : Curve}
    (ha : 0 < a) (hu : u.valid) (hC : FreeChord s C) (hN₁ : FreeChord s.opp N₁)
    (hN₂ : FreeChord s.opp N₂)
    (hchart : EqOn ((exchange ∘ (incident C s.sign).chart ∘ exchange) ∘
        (incident N₂ s.opp.sign).chart)
      ((incident N₁ s.opp.sign).chart ∘ dilation a) (closure half)) :
    ((u.inSide (incident C s.sign)).flip).inSide (incident N₂ s.opp.sign) =
      (u.flip.inSide (incident N₁ s.opp.sign)).dil a⁻¹ := by
  have hsopp : s.opp.opp = s := by cases s <;> rfl
  obtain ⟨b, i, h, -, e, -⟩ := exists_rayMap hC
  obtain ⟨b₂, i₂, h₂, -, e₂, -⟩ := exists_rayMap hN₂
  obtain ⟨b₁, i₁, h₁, -, e₁, -⟩ := exists_rayMap hN₁
  have hv := inSide_valid_of_free hu hC.1 hC.2.1 hC.2.2
  have key : ∀ r : ℝ, 0 < r → (b (b₂ r)⁻¹)⁻¹ = b₁ (a * r) := fun r hr => by
    have hp := inv_pos.2 (h₂ r hr).1
    have h0 := hchart (N9_8.realPt_mem_closure_half (s.opp.sign * r))
    simp only [Function.comp_apply] at h0
    rw [N61_1.dilation_realPt, show a * (s.opp.sign * r) = s.opp.sign * (a * r) by ring,
      (h₁ (a * r) (mul_pos ha hr)).2.2.2.2.2.2, (h₂ r hr).2.2.2.2.2.2,
      exchange_realPt_sign (h₂ r hr).1, hsopp, (h _ hp).2.2.2.2.2.2,
      exchange_realPt_sign (h _ hp).1] at h0
    exact sign_mul_inj s.opp h0
  rw [e₂, e₁, Wall.flip_eq hv, Wall.flip_eq hu, Wall.inSide_top_eq, e]
  show (⟨-u.top, (((u.steps.map fun m => (i m.1, m.2)).reverse).map
      fun m => (m.1⁻¹, m.2)).map fun m => (i₂ m.1, m.2)⟩ : Wall) =
    ⟨-u.top, ((u.steps.reverse.map fun m => (m.1⁻¹, m.2)).map fun m => (i₁ m.1, m.2)).map
      fun m => (a⁻¹ * m.1, m.2)⟩
  rw [← List.map_reverse, List.map_map, List.map_map, List.map_map, List.map_map]
  refine congrArg (Wall.mk (-u.top)) (List.map_congr_left fun m hm => Prod.ext ?_ rfl)
  show i₂ (i m.1)⁻¹ = a⁻¹ * i₁ m.1⁻¹
  have hm0 := mem_steps_pos hu (List.mem_reverse.1 hm)
  have hp1 := inv_pos.2 (h m.1 hm0).2.1
  have hp2 := (h₂ _ hp1).2.1
  have h0 := key _ hp2
  rw [(h₂ _ hp1).2.2.2.1, inv_inv, (h m.1 hm0).2.2.2.1] at h0
  rw [h0, (h₁ _ (mul_pos ha hp2)).2.2.1, inv_mul_cancel_left₀ ha.ne']

theorem ae_Ioi_inv {P : ℝ → Prop} (hP : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), P r) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), P r⁻¹ := by
  rw [ae_restrict_iff' measurableSet_Ioi] at hP ⊢
  let N : Set ℝ := {x ∈ Ioi (0 : ℝ) | ¬ P x}
  have hN0 : volume N = 0 := by
    have h0 : volume {x | ¬ (x ∈ Ioi (0 : ℝ) → P x)} = 0 := ae_iff.1 hP
    convert h0 using 2; ext x; simp [N]
  have hdiff : DifferentiableOn ℝ (fun x : ℝ => x⁻¹) (Ioi (0 : ℝ)) :=
    fun x hx => (hasDerivAt_inv (ne_of_gt hx)).differentiableAt.differentiableWithinAt
  have him0 : volume ((fun x : ℝ => x⁻¹) '' N) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (μ := volume)
      (hdiff.mono fun _ h => h.1) hN0
  have hsub : {x | ¬ (x ∈ Ioi (0 : ℝ) → P x⁻¹)} ⊆ (fun x : ℝ => x⁻¹) '' N := fun x hx => by
    simp only [mem_setOf_eq, Classical.not_imp] at hx
    exact ⟨x⁻¹, ⟨show (0 : ℝ) < x⁻¹ from inv_pos.2 hx.1, hx.2⟩, inv_inv x⟩
  exact ae_iff.2 (measure_mono_null hsub him0)

theorem eventually_comp_iff {g gi : ℝ → ℝ} {x : ℝ} (hg : ContinuousAt g x)
    (hgi : ContinuousAt gi (g x)) (hl : gi (g x) = x) (hr : ∀ᶠ y in 𝓝 (g x), g (gi y) = y)
    (P : ℝ → Prop) : (∀ᶠ y in 𝓝 (g x), P y) ↔ ∀ᶠ y in 𝓝 x, P (g y) := by
  refine ⟨fun h => hg.eventually h, fun h => ?_⟩
  have h1 : ∀ᶠ y in 𝓝 (g x), P (g (gi y)) :=
    hgi.eventually (p := fun t => P (g t)) (by rw [hl]; exact h)
  filter_upwards [h1, hr] with y h1 h2
  rwa [h2] at h1

/-- The boundary map read through `exchange` and a dilation: `x ↦ (b (c x))⁻¹`. -/
theorem rayMap_inv_props {s : Side} {N : Curve} (hN : FreeChord s N) {c : ℝ} (hc : 0 < c) :
    ∃ g : ℝ → ℝ,
      (∀ x : ℝ, 0 < x → 0 < g x ∧
        exchange ((incident N s.sign).chart (realPt (s.sign * (c * x)))) =
          realPt (s.opp.sign * g x) ∧
        ∀ P : ℝ → Prop, (∀ᶠ r in 𝓝 (g x), P r) ↔ ∀ᶠ y in 𝓝 x, P (g y)) ∧
      (∀ P : ℝ → Prop, (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), P r) →
        ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), P (g x)) ∧
      (∀ w : Wall, w.valid → ∀ x : ℝ, 0 < x → (∀ i, w.pos i ≠ g x) →
        (w.flip.inSide (incident N s.sign)).val (c * x) = -w.val (g x)) := by
  obtain ⟨b, bi, h, hae, -, hval⟩ := exists_rayMap hN
  have hcx : ∀ x : ℝ, 0 < x → 0 < c * x := fun x hx => mul_pos hc hx
  refine ⟨fun x => (b (c * x))⁻¹, fun x hx => ⟨inv_pos.2 (h _ (hcx x hx)).1, ?_, fun P => ?_⟩,
    fun P hP => ?_, fun w hw x hx hne => ?_⟩
  · rw [(h _ (hcx x hx)).2.2.2.2.2.2, exchange_realPt_sign (h _ (hcx x hx)).1]
  · have hb0 := (h _ (hcx x hx)).1
    have h1 : ContinuousAt (fun x : ℝ => c * x) x := by fun_prop
    have h2 : ContinuousAt (fun x : ℝ => b (c * x)) x :=
      ContinuousAt.comp (g := b) (f := fun x : ℝ => c * x) (h _ (hcx x hx)).2.2.2.2.1 h1
    have h3 : ContinuousAt (fun r : ℝ => bi r⁻¹) (b (c * x))⁻¹ := by
      refine ContinuousAt.comp (g := bi) (f := fun r : ℝ => r⁻¹) ?_
        (continuousAt_inv₀ (inv_pos.2 hb0).ne')
      show ContinuousAt bi ((b (c * x))⁻¹)⁻¹
      rw [inv_inv]; exact (h _ hb0).2.2.2.2.2.1
    refine eventually_comp_iff (g := fun x => (b (c * x))⁻¹) (gi := fun r => c⁻¹ * bi r⁻¹)
      (h2.inv₀ hb0.ne') (continuousAt_const.mul h3) ?_ ?_ P
    · show c⁻¹ * bi ((b (c * x))⁻¹)⁻¹ = x
      rw [inv_inv, (h _ (hcx x hx)).2.2.1, inv_mul_cancel_left₀ hc.ne']
    · filter_upwards [Ioi_mem_nhds (inv_pos.2 hb0)] with y hy
      show (b (c * (c⁻¹ * bi y⁻¹)))⁻¹ = y
      rw [mul_inv_cancel_left₀ hc.ne', (h _ (inv_pos.2 hy)).2.2.2.1, inv_inv]
  · have h1 := hae (fun r => P r⁻¹) (ae_Ioi_inv hP)
    exact (ae_Ioi_comp_iff_of_hasDerivAt_pos (f := fun x => c * x) (g := fun y => c⁻¹ * y)
      (fun x hx => hcx x hx) (fun y hy => mul_pos (inv_pos.2 hc) hy)
      (fun x _ => inv_mul_cancel_left₀ hc.ne' x) (fun y _ => mul_inv_cancel_left₀ hc.ne' y)
      (fun x _ => ⟨c, hc, by simpa using (hasDerivAt_id x).const_mul c⟩)
      (fun r => P (b r)⁻¹)).1 h1
  · have hb0 := (h _ (hcx x hx)).1
    have h1 := Wall.flip_val_of_ne hw (inv_pos.2 hb0) hne
    rw [inv_inv] at h1
    rw [hval w.flip (Wall.valid_flip hw) _ (hcx x hx), h1]

theorem ae_ne_pos (w : Wall) : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), ∀ i, w.pos i ≠ r := by
  have h0 : volume.restrict (Ioi (0 : ℝ)) (Set.range w.pos) = 0 :=
    (Set.toFinite _).measure_zero _
  have h1 : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), r ∉ Set.range w.pos := compl_mem_ae_iff.2 h0
  exact h1.mono fun r hr i hi => hr ⟨i, hi⟩

/-- The wall left by an upward walk drawn in the pocket of `U₁`, compared with the wall left by its
image, after turning. -/
theorem physRemaining_inSide_pullback {s : Side} {c : ℝ} {u : Wall} {U₁ U' N₂ N : Curve}
    (hc : 0 < c) (hu : u.valid) (hU₁ : FreeChord s U₁) (hU' : FreeChord s.opp U')
    (hU : FreeChord s.opp (U'.map (incident U₁ s.sign).chart))
    (hd₁ : physDescribes s (u.inSide (incident U₁ s.sign)) U'
      (physRemaining s (u.inSide (incident U₁ s.sign)) U'))
    (hd₀ : physDescribes s u (U'.map (incident U₁ s.sign).chart)
      (physRemaining s u (U'.map (incident U₁ s.sign).chart)))
    (hN₂ : FreeChord s.opp N₂) (hN : FreeChord s.opp N)
    (hchart : EqOn ((exchange ∘ InverseOn
        (incident (U'.map (incident U₁ s.sign).chart) s.opp.sign).chart (closure half) ∘
          (incident U₁ s.sign).chart ∘ (incident U' s.opp.sign).chart ∘ exchange) ∘
        (incident N₂ s.opp.sign).chart)
      ((incident N s.opp.sign).chart ∘ dilation c) (closure half)) :
    ((physRemaining s (u.inSide (incident U₁ s.sign)) U').flip).inSide (incident N₂ s.opp.sign) =
      ((physRemaining s u (U'.map (incident U₁ s.sign).chart)).flip.inSide
        (incident N s.opp.sign)).dil c⁻¹ := by
  have hsopp : s.opp.opp = s := by cases s <;> rfl
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hq₁ := incident_stripChart_free hU₁.1 hU₁.2.1 hU₁.2.2
  have hbase₁ := incident_image_base hU₁.1 hU₁.2.1 hU₁.2.2
  have hbank' : (incident U' s.opp.sign).chart '' s.physicalRay = U'.openTrace := by
    have h := (incident_side_of_free hU'.1 hU'.2.1 hU'.2.2).2.2.2.2.2.2.2.2
    rwa [hsopp] at h
  have hop := (map_ends_and_openTrace hK hU'.2.1.2.2 hq₁.1.1.2 hq₁.2 hU'.1).2.2.2
  generalize hUeq : U'.map (incident U₁ s.sign).chart = U at hU hd₀ hchart hop ⊢
  have hqU := (incident_side_of_free hU.1 hU.2.1 hU.2.2).2.1
  have hbankU : (incident U s.opp.sign).chart '' s.physicalRay = U.openTrace := by
    have h := (incident_side_of_free hU.1 hU.2.1 hU.2.2).2.2.2.2.2.2.2.2
    rwa [hsopp] at h
  obtain ⟨b₁, _, h₁, -, -, hval₁⟩ := exists_rayMap hU₁
  obtain ⟨g₂, hg₂, hae₂, hfl₂⟩ := rayMap_inv_props hN₂ one_pos
  obtain ⟨g, hg, hae, hfl⟩ := rayMap_inv_props hN hc
  simp only [one_mul] at hg₂ hfl₂
  generalize physRemaining s (u.inSide (incident U₁ s.sign)) U' = W₁ at hd₁ ⊢
  generalize physRemaining s u U = W₀ at hd₀ ⊢
  -- the two charts agree along the boundary maps
  have key : ∀ x : ℝ, 0 < x →
      (incident U₁ s.sign).chart ((incident U' s.opp.sign).chart (realPt (s.sign * g₂ x))) =
        (incident U s.opp.sign).chart (realPt (s.sign * g x)) := fun x hx => by
    have h0 := hchart (N9_8.realPt_mem_closure_half (s.opp.sign * x))
    simp only [Function.comp_apply] at h0
    rw [N61_1.dilation_realPt, show c * (s.opp.sign * x) = s.opp.sign * (c * x) by ring,
      (hg₂ x hx).2.1, hsopp] at h0
    have h1 := congrArg exchange h0
    rw [N3_2.exchange_exchange, (hg x hx).2.1, hsopp] at h1
    have hm : (incident U₁ s.sign).chart ((incident U' s.opp.sign).chart
        (realPt (s.sign * g₂ x))) ∈ (incident U s.opp.sign).chart '' s.physicalRay := by
      rw [hbankU, hop, ← hbank']
      exact mem_image_of_mem _ (mem_image_of_mem _ ⟨_, sign_mul_mem_ray s (hg₂ x hx).1, rfl⟩)
    obtain ⟨_, ⟨y, -, rfl⟩, hye⟩ := hm
    rw [← hye, N6_6Branch.inverse_at hqU (N9_8.realPt_mem_closure_half y)] at h1
    rw [← hye, h1]
  have hcl : ∀ r : ℝ, (incident U' s.opp.sign).chart (realPt r) ∈ closure half := fun r =>
    mapsTo_incident_free hU' (N9_8.realPt_mem_closure_half r)
  have hray : ∀ w ∈ closure half,
      ((incident U₁ s.sign).chart w ∈ s.physicalRay ↔ w ∈ s.physicalRay) := fun w hw => by
    constructor
    · intro h
      rw [← hbase₁] at h
      obtain ⟨_, ⟨z, hz, rfl⟩, hze⟩ := h
      rw [← hq₁.2 (N9_8.realPt_mem_closure_half z) hw hze]
      exact ⟨z, hz, rfl⟩
    · intro h
      rw [← hbase₁]; exact mem_image_of_mem _ h
  have horig : ∀ x : ℝ, 0 < x → (physOriginal s U' (g₂ x) ↔ physOriginal s U (g x)) :=
    fun x hx => by
      unfold physOriginal
      rw [(hg₂ x hx).2.2, (hg x hx).2.2]
      refine eventually_congr ?_
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [← key y hy, hray _ (hcl _)]
  have hv₁ := Wall.valid_flip hd₁.1
  have hv₀ := Wall.valid_flip hd₀.1
  have hvN := inSide_valid_of_free hv₀ hN.1 hN.2.1 hN.2.2
  refine wall_eq_of_ae_val (inSide_valid_of_free hv₁ hN₂.1 hN₂.2.1 hN₂.2.2)
    (Wall.valid_dil (inv_pos.2 hc) hvN)
    (Wall.inSide_diff_ne_zero _ _ (Wall.flip_diff_ne_zero hd₁.1 hd₁.2.1))
    (Wall.dil_diff_ne_zero _ _ (Wall.inSide_diff_ne_zero _ _
      (Wall.flip_diff_ne_zero hd₀.1 hd₀.2.1))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hae₂ _ hd₁.2.2, hae _ hd₀.2.2,
    hae₂ _ (ae_ne_pos W₁), hae _ (ae_ne_pos W₀)] with x hx h1 h0 j1 j0
  rw [Wall.val_dil (inv_pos.2 hc), show x / c⁻¹ = c * x by rw [div_inv_eq_mul, mul_comm],
    hfl₂ W₁ hd₁.1 x hx j1, hfl W₀ hd₀.1 x hx j0, h1, h0]
  refine congrArg Neg.neg ?_
  unfold physExposed
  by_cases ho : physOriginal s U' (g₂ x)
  · rw [if_pos ho, if_pos ((horig x hx).1 ho)]
    obtain ⟨w, hw, hwe⟩ := (ho.self_of_nhds : (incident U' s.opp.sign).chart
      (realPt (s.sign * g₂ x)) ∈ s.physicalRay)
    obtain ⟨hw0, hwa⟩ := sign_mul_abs hw
    have e1 : (incident U' s.opp.sign).atReal (s.sign * g₂ x) = w := by
      unfold Pocket.atReal; rw [← hwe]; exact Complex.ofReal_re w
    have e2 : (incident U s.opp.sign).atReal (s.sign * g x) = s.sign * b₁ |w| := by
      unfold Pocket.atReal
      rw [← key x hx, ← hwe, ← hwa, (h₁ |w| hw0).2.2.2.2.2.2, abs_sign_mul s hw0]
      exact Complex.ofReal_re _
    rw [e1, e2, abs_sign_mul s (h₁ |w| hw0).1, hval₁ u hu |w| hw0]
  · rw [if_neg ho, if_neg fun h => ho ((horig x hx).2 h)]

/-! ### 4. A Borel code for the ordinary law of a two-wall profile -/

theorem measurable_kernel_map_fun {A X Y : Type} [MeasurableSpace A] [MeasurableSpace X]
    [MeasurableSpace Y] (κ : Kernel A X) [IsSFiniteKernel κ] {Φ : A × X → Y} (hΦ : Measurable Φ) :
    Measurable fun a => (κ a).map fun x => Φ (a, x) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have heq : (fun a => ((κ a).map fun x => Φ (a, x)) E) =
      fun a => κ a (Prod.mk a ⁻¹' (Φ ⁻¹' E)) :=
    funext fun a => Measure.map_apply (hΦ.comp measurable_prodMk_left) hE
  rw [heq]; exact Kernel.measurable_kernel_prodMk_left (hΦ hE)

theorem measurable_safe {A X : Type} [MeasurableSpace A] [MeasurableSpace X] {ν : A → Measure X}
    (hν : Measurable ν) (x₀ : X) :
    Measurable fun a => if IsProbabilityMeasure (ν a) then ν a else Measure.dirac x₀ := by
  have hm : MeasurableSet {a | IsProbabilityMeasure (ν a)} := by
    have he : {a | IsProbabilityMeasure (ν a)} = {a | ν a univ = 1} := by
      ext a; exact ⟨fun h => h.measure_univ, fun h => ⟨h⟩⟩
    rw [he]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp hν) (measurableSet_singleton 1)
  exact Measurable.ite hm hν measurable_const

theorem isProbabilityMeasure_safe {X : Type} [MeasurableSpace X] (ν : Measure X) (x₀ : X) :
    IsProbabilityMeasure (if IsProbabilityMeasure ν then ν else Measure.dirac x₀) := by
  split_ifs with h
  · exact h
  · infer_instance

/-- A Borel code for `w ↦ chordal k w`. -/
def chordalCode (k : ℝ) (hk : 0 < k) (w : Word) : Measure Curve :=
  let L := (N5_3.exists_word_field_kernel k hk).choose
  (if IsProbabilityMeasure (L w) then L w else Measure.dirac 0).map
    fun h : HField => Curve.ofRaw (PathMeasurable.raw (sampleStage (k, w, h)))

theorem measurable_samplePath {k : ℝ} (hsamp : Sampler sampleStage) :
    Measurable fun wh : Word × HField =>
      Curve.ofRaw (PathMeasurable.raw (sampleStage (k, wh.1, wh.2))) :=
  PathMeasurable.measurable_path'.comp
    (hsamp.1.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))

theorem measurable_chordalCode {k : ℝ} (hk : 0 < k) (hsamp : Sampler sampleStage) :
    Measurable (chordalCode k hk) := by
  let κ : Kernel Word HField :=
    ⟨fun w => if IsProbabilityMeasure ((N5_3.exists_word_field_kernel k hk).choose w)
        then (N5_3.exists_word_field_kernel k hk).choose w else Measure.dirac 0,
      measurable_safe (N5_3.exists_word_field_kernel k hk).choose_spec.1 0⟩
  haveI : IsMarkovKernel κ := ⟨fun w => isProbabilityMeasure_safe _ _⟩
  exact measurable_kernel_map_fun κ (measurable_samplePath (k := k) hsamp)

theorem isProbabilityMeasure_chordalCode {k : ℝ} (hk : 0 < k) (hsamp : Sampler sampleStage)
    (w : Word) : IsProbabilityMeasure (chordalCode k hk w) := by
  have hm : Measurable fun h : HField =>
      Curve.ofRaw (PathMeasurable.raw (sampleStage (k, w, h))) :=
    (measurable_samplePath (k := k) hsamp).comp measurable_prodMk_left
  exact isProbabilityMeasure_map_safe _ _ hm

theorem chordalCode_eq {k : ℝ} (hk : ordinary k) (hsamp : Sampler sampleStage)
    {w : Word} (hw : w.ready) : chordalCode k hk.1 w = chordal k w := by
  have hLw : (N5_3.exists_word_field_kernel k hk.1).choose w = w.field k :=
    (N5_3.exists_word_field_kernel k hk.1).choose_spec.2 w hw.1
  have hprob : IsProbabilityMeasure (w.field k) := N7_1F.isProb_word k w
  have hm : Measurable fun h : HField =>
      Curve.ofRaw (PathMeasurable.raw (sampleStage (k, w, h))) :=
    (measurable_samplePath (k := k) hsamp).comp measurable_prodMk_left
  unfold chordalCode
  simp only [hLw, hprob, ↓reduceIte]
  rw [← N4_1.coupled_snd' hk.1 hw.1, Measure.map_map hm measurable_snd]
  have hcongr : ∀ᵐ p ∂coupled k w,
      ((fun h : HField => Curve.ofRaw (PathMeasurable.raw (sampleStage (k, w, h)))) ∘ Prod.snd) p =
      Curve.ofRaw (PathMeasurable.raw p.1) :=
    (hsamp.2 k hk w hw).mono fun p hp => by
      show Curve.ofRaw (PathMeasurable.raw (sampleStage (k, w, p.2))) = _
      rw [hp]
  rw [Measure.map_congr hcongr]
  have hmap1 : (coupled k w).map (fun p => Curve.ofRaw (PathMeasurable.raw p.1)) =
      (stageLaw k w).map (fun a => Curve.ofRaw (PathMeasurable.raw a)) := by
    rw [← N15_6.coupled_fst hk.1 hw.1, Measure.map_map PathMeasurable.measurable_path' measurable_fst]
    rfl
  rw [hmap1]
  unfold chordal
  obtain ⟨e, X, ⟨-, -, hae⟩, hXa, hlaw⟩ : IsStageLaw k w (stageLaw k w) :=
    N2_6.isStageLaw_stageLaw hk.1 hw.1
  have hgood : ∀ᵐ a ∂stageLaw k w, a ∈ PathMeasurable.good := by
    rw [← hlaw, ae_map_iff (p := fun a : Stage => a ∈ PathMeasurable.good) hXa
      PathMeasurable.measurableSet_good]
    exact hae.mono fun _ h => PathMeasurable.good_of_generated h.2
  exact Measure.map_congr (hgood.mono fun a ha => (PathMeasurable.path_eq_raw ha).symm)

theorem Wall.change_add_eq {u : Wall} (hu : u.valid) (a : ℝ) :
    u.change (fun x => a + x) = ⟨a + u.bottom, u.steps⟩ := by
  unfold Wall.change
  refine congrArg (Wall.mk (a + u.bottom)) (List.ext_getElem (by simp) fun n hn1 hn2 => ?_)
  simp only [List.getElem_map]
  have hp : (u.steps[n]'hn2).1 = u.pos ⟨n, hn2⟩ := by simp [Wall.pos, List.get_eq_getElem]
  have hd : (u.steps[n]'hn2).2 = u.diff ⟨n, hn2⟩ := by simp [Wall.diff, List.get_eq_getElem]
  refine Prod.ext rfl ?_
  rw [hp, show a + u.val (u.pos ⟨n, hn2⟩) - (a + u.prior (u.pos ⟨n, hn2⟩)) =
    u.val (u.pos ⟨n, hn2⟩) - u.prior (u.pos ⟨n, hn2⟩) by ring,
    wall_val_sub_prior_at_pos hu ⟨n, hn2⟩, hd]

/-- The marks of the actual word on one side. -/
def actualSideCode (k : ℝ) (s : Side) (u : Wall) : Marks :=
  (0, avoid k + u.bottom) :: u.steps.map fun m => (s.sign * m.1, m.2)

theorem measurable_actualSideCode (k : ℝ) (s : Side) : Measurable (actualSideCode k s) :=
  measurable_list_cons.comp
    ((measurable_const.prodMk (measurable_const.add measurable_wall_bottom)).prodMk
      ((N42_1ListCode.measurable_map_list
        ((measurable_const.mul measurable_fst).prodMk measurable_snd)).comp measurable_wall_steps))

def actualTwoCode (k : ℝ) (uu : Wall × Wall) : Word :=
  ⟨actualSideCode k .left uu.1, actualSideCode k .right uu.2⟩

theorem measurable_actualTwoCode (k : ℝ) : Measurable (actualTwoCode k) :=
  measurable_word_of (((measurable_actualSideCode k .left).comp measurable_fst).prodMk
    ((measurable_actualSideCode k .right).comp measurable_snd))

theorem actualTwoCode_eq {k : ℝ} {p : Profile} (hp : p.valid) (hone : p.one = none) :
    actualTwoCode k (p.wall .left, p.wall .right) = p.actual k := by
  have h : ∀ s : Side, p.wallWeights k id s = actualSideCode k s (p.wall s) := fun s => by
    unfold Profile.wallWeights
    rw [if_pos (show p.required s from Or.inl hone)]
    show ((p.wall s).change fun x => avoid k + x).marks s = _
    rw [Wall.change_add_eq (hp.1 s)]
    rfl
  show (⟨_, _⟩ : Word) = ⟨p.wallWeights k id .left, p.wallWeights k id .right⟩
  rw [h, h]

/-- Curves which reach the pole and avoid both open rays. -/
def avoidBoth : Set Curve :=
  {c | c.finish = pole ∧ Disjoint c.trace Side.left.physicalRay ∧
    Disjoint c.trace Side.right.physicalRay}

theorem measurableSet_avoidBoth : MeasurableSet avoidBoth :=
  (N1_1.measurable_run 1 (MeasurableSet.singleton pole)).inter
    ((measurableSet_disjoint_ray .left).inter (measurableSet_disjoint_ray .right))

/-- A Borel code for the ordinary law of a two-wall profile. -/
def twoWallOrdCode (k : ℝ) (hk : 0 < k) (uu : Wall × Wall) : Measure Curve :=
  normalize ((chordalCode k hk (actualTwoCode k uu)).restrict avoidBoth)

theorem measurable_twoWallOrdCode {k : ℝ} (hk : 0 < k) (hsamp : Sampler sampleStage) :
    Measurable (twoWallOrdCode k hk) := by
  have hm : Measurable (fun uu : Wall × Wall => chordalCode k hk (actualTwoCode k uu)) :=
    (measurable_chordalCode hk hsamp).comp (measurable_actualTwoCode k)
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have heq : (fun uu : Wall × Wall => twoWallOrdCode k hk uu S) =
      fun uu => (chordalCode k hk (actualTwoCode k uu) avoidBoth)⁻¹ *
        chordalCode k hk (actualTwoCode k uu) (S ∩ avoidBoth) := funext fun uu => by
    unfold twoWallOrdCode normalize
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Measure.restrict_apply hS]
  rw [heq]
  exact ((Measure.measurable_coe measurableSet_avoidBoth).comp hm).inv.mul
    ((Measure.measurable_coe (hS.inter measurableSet_avoidBoth)).comp hm)

theorem normalize_univ_le {X : Type} [MeasurableSpace X] (μ : Measure X) :
    normalize μ univ ≤ 1 := by
  show ((μ univ)⁻¹ • μ) univ ≤ 1
  rw [Measure.smul_apply, smul_eq_mul, mul_comm]
  exact ENNReal.mul_inv_le_one _

theorem twoWallOrdCode_eq {k : ℝ} (hk : ordinary k) (hsamp : Sampler sampleStage)
    {p : Profile} (hp : p.valid) (he : p.endsOK) (hone : p.one = none) :
    twoWallOrdCode k hk.1 (p.wall .left, p.wall .right) = p.ordinaryLaw k := by
  have hE : avoidBoth = {c : Curve | p.avoids c} := by
    ext c
    constructor
    · rintro ⟨hf, hL, hR⟩
      exact ⟨hf, fun s _ => by cases s <;> assumption⟩
    · rintro ⟨hf, h⟩
      exact ⟨hf, h .left (Or.inl hone), h .right (Or.inl hone)⟩
  unfold twoWallOrdCode Profile.ordinaryLaw Profile.restricted
  rw [actualTwoCode_eq hp hone, chordalCode_eq hk hsamp (Profile.actual_ready hk hp he), hE]

/-! ### 5. Walls after an upward walk -/

theorem inSide_val_exists {s : Side} {u : Wall} {U : Curve} (hu : u.valid) (hU : FreeChord s U)
    {x : ℝ} (hx : 0 ≤ x) :
    ∃ y : ℝ, 0 ≤ y ∧ (u.inSide (incident U s.sign)).val x = u.val y := by
  rcases hx.eq_or_lt with rfl | hx
  · refine ⟨0, le_rfl, ?_⟩
    rw [Wall.val_zero (inSide_valid_of_free hu hU.1 hU.2.1 hU.2.2), Wall.val_zero hu]
    rfl
  · obtain ⟨b, _, h, -, -, hval⟩ := exists_rayMap hU
    exact ⟨b x, (h x hx).1.le, hval u hu x hx⟩

theorem inSide_endsOK_iff (u : Wall) (q : Pocket) : (u.inSide q).endsOK ↔ u.endsOK := by
  unfold Wall.endsOK
  rw [Wall.inSide_top_eq]
  exact Iff.rfl

theorem inSide_nonneg_iff {s : Side} {u : Wall} {U : Curve} (hu : u.valid) (hU : FreeChord s U) :
    (∀ x : ℝ, 0 ≤ x → 0 ≤ (u.inSide (incident U s.sign)).val x) ↔
      ∀ x : ℝ, 0 ≤ x → 0 ≤ u.val x := by
  constructor
  · intro h x hx
    rcases hx.eq_or_lt with rfl | hx
    · have h0 := h 0 le_rfl
      rw [Wall.val_zero (inSide_valid_of_free hu hU.1 hU.2.1 hU.2.2)] at h0
      rw [Wall.val_zero hu]; exact h0
    · obtain ⟨b, bi, hb, -, -, hval⟩ := exists_rayMap hU
      have h0 := h (bi x) (hb x hx).2.1.le
      rwa [hval u hu _ (hb x hx).2.1, (hb x hx).2.2.2.1] at h0
  · intro h x hx
    obtain ⟨y, hy, e⟩ := inSide_val_exists hu hU hx
    rw [e]; exact h y hy

theorem remainingOK_inSide {s : Side} {u w : Wall} {U : Curve} (hu : u.valid)
    (hU : FreeChord s U) :
    RemainingOK (u.inSide (incident U s.sign)) w ↔ RemainingOK u w := by
  unfold RemainingOK
  rw [inSide_endsOK_iff, inSide_nonneg_iff hu hU]

theorem afterUp_good {p : Profile} {s : Side} {U : Curve} (hp : p.valid) (he : p.endsOK)
    (hs : p.required s) (hUp : UpProps s (p.wall s) U) :
    (p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).valid ∧
      (p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).endsOK := by
  have hU := hUp.1
  obtain ⟨-, hq, hqs, -⟩ := incident_side_of_free hU.1 hU.2.1 hU.2.2
  have hue := he s hs
  exact ⟨Profile.afterUp_valid hp hUp.2.1.1 hU.1 hU.2.1 hU.2.2 hq hqs,
    Profile.afterUp_endsOK hp he ⟨(hUp.2.2.1 hue).ge, (hUp.2.2.2.1 hue).ge⟩
      hU.1 hU.2.1 hU.2.2 hq hqs⟩

/-! ### 6. Pushing an upward walk into a pocket -/

theorem upWalk_push_pocket {k : ℝ} {s : Side} {u : Wall} {U M₁ : Curve} (hk : ordinary k)
    (hu : u.valid) (h73 : N7_3At k) (hU : FreeChord s U) (hM₁ : FreeChord s M₁) :
    FreeChord s (M₁.map (incident U s.sign).chart) ∧
    ((bufferedWalks k s (u.inSide (incident U s.sign)) M₁).map Prod.fst).map
        (fun c => c.map (incident U s.sign).chart) =
      (bufferedWalks k s u (M₁.map (incident U s.sign).chart)).map Prod.fst := by
  have hsc := incident_stripChart_free hU.1 hU.2.1 hU.2.2
  obtain ⟨hMs, hMh, hMf, a, ha, hch⟩ := stripChart_incident_push_dil hsc (incident_dom_subset hU)
    (incident_image_base hU.1 hU.2.1 hU.2.2) hM₁.1 hM₁.2.1 hM₁.2.2
  exact ⟨⟨hMs, hMh, hMf⟩, upWalk_push_stripChart_eq hk hu
    (inSide_valid_of_free hu hU.1 hU.2.1 hU.2.2) ha h73 hsc hM₁.1 hM₁.2.1 hM₁.2.2 hMs hMh hMf hch
    (wall_inSide_comp_dil ha hu hU hM₁ ⟨hMs, hMh, hMf⟩ hch)⟩

theorem given_of_map {Ω X A C : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSpace C] {P : Measure Ω} {R : Ω → X} {F : X → A} {G : X → C}
    {K : A → Measure C} (hR : AEMeasurable R P) (hF : Measurable F) (hG : Measurable G)
    (h : Given (P.map R) F G K) : Given P (F ∘ R) (G ∘ R) K := by
  have e : (P.map R).map F = P.map (F ∘ R) :=
    AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hR
  obtain ⟨-, -, h3, h4, h5⟩ := h
  rw [e] at h3 h4
  refine ⟨hF.comp_aemeasurable hR, hG.comp_aemeasurable hR, h3, h4, fun A B hA hB => ?_⟩
  have h6 := h5 A B hA hB
  have hKB : AEMeasurable (fun a => K a B) (P.map (F ∘ R)) :=
    (Measure.measurable_coe hB).comp_aemeasurable h3
  have h7 : (P.map R) {x | F x ∈ A ∧ G x ∈ B} = P {ω | (F ∘ R) ω ∈ A ∧ (G ∘ R) ω ∈ B} :=
    Measure.map_apply_of_aemeasurable hR ((hF hA).inter (hG hB))
  rw [← h7, h6, ← setLIntegral_map_aem hA hKB (hF.comp_aemeasurable hR),
    ← e]
  exact (setLIntegral_map_aem hA (e.symm ▸ hKB) hF.aemeasurable).symm

/-! ### 7. The fibre over the first upward walk -/

set_option maxHeartbeats 1000000 in
/-- Given the first walk `U`, the exchange of the second walk inside the pocket of `U`. -/
theorem up_fiber_left {k : ℝ} {p : Profile} {U : Curve}
    (hk : ordinary k) (hp : p.valid) (he : p.endsOK) (hone : p.one = none)
    (h72 : N7_2At k) (h73 : N7_3At k) (hup : UpExchangeAt k)
    (hUp : UpProps .left (p.wall .left) U)
    {κ : Kernel Curve Curve} [IsMarkovKernel κ]
    (hκ : ∀ M, κ M = upWalkCode k hk.1 .right (p.wall .right, M)) {ν : Measure Curve}
    (hν : ν = inChart (incident U Side.right.sign).chart ((p.afterUp .left
      (incident U Side.right.sign) (physRemaining .left (p.wall .left) U)).ordinaryLaw k)) :
    let p₁ := p.afterUp .left (incident U Side.right.sign) (physRemaining .left (p.wall .left) U)
    let U₂ : Curve → Curve := fun C => readRight (U, C)
    let p₂ : Curve → Profile := fun C => p₁.afterUp .right (incident (U₂ C) Side.left.sign)
      (physRemaining .right (p₁.wall .right) (U₂ C))
    (∀ᵐ C ∂(ν ⊗ₘ κ).map Prod.snd,
      N3_2.joinRight (U, U₂ C) = C ∧ UpProps .right (p₁.wall .right) (U₂ C)) ∧
    Given (ν ⊗ₘ κ) Prod.snd Prod.fst (fun C =>
      inChart ((incident U Side.right.sign).chart ∘ (incident (U₂ C) Side.left.sign).chart)
        ((p₂ C).ordinaryLaw k)) := by
  intro p₁ U₂ p₂
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hU : FreeChord .right U := hUp.1
  obtain ⟨hp₁v, hp₁e⟩ : p₁.valid ∧ p₁.endsOK :=
    afterUp_good hp he (show p.required .left from Or.inl hone) hUp
  have hp₁one : p₁.one = none := hone
  have hp₁r : p₁.required .right := Or.inl hp₁one
  have hp₁w : p₁.wall .right = (p.wall .right).inSide (incident U Side.right.sign) :=
    (Profile.afterUp_wall_opp p .left _ _).trans (if_pos (show p.required .right from Or.inl hone))
  have huR := hp.1 .right
  have hq := continuousOn_incident_free hU.1 hU.2.1 hU.2.2
  obtain ⟨-, -, -, hprob₁, hmid₁⟩ := ordinaryLaw_of_n7_2 hp₁e (h72 p₁ hp₁v)
  have hc₁ : ∀ᵐ c ∂p₁.ordinaryLaw k, FreeChord .right c :=
    hmid₁.mono fun c hc => freeChord_of_middle hc hp₁r
  have hqm : AEMeasurable (fun c : Curve => c.map (incident U Side.right.sign).chart)
      (p₁.ordinaryLaw k) :=
    N17_2Chart.aemeasurable_map hK hq (hc₁.mono fun _ hc => hc.2.1.2.2)
  have hν' : ν = (p₁.ordinaryLaw k).map
      (fun c : Curve => c.map (incident U Side.right.sign).chart) := hν
  haveI := hprob₁
  haveI : IsProbabilityMeasure ν := by
    rw [hν']; exact (Measure.isProbabilityMeasure_map_iff hqm).2 hprob₁
  have hfM : Measurable U₂ := measurable_readRight.comp measurable_prodMk_left
  have hjM : Measurable fun C : Curve => N3_2.joinRight (U, C) :=
    N3_2.measurable_joinRight.comp measurable_prodMk_left
  have hjeq : ∀ c : Curve, halfChord c →
      N3_2.joinRight (U, c) = c.map (incident U Side.right.sign).chart :=
    fun c hc => pocketTransport_eq (s := .left) hU.1 hU.2.1 hU.2.2 hc
  have hreq : ∀ c : Curve, c.Simple → halfChord c →
      U₂ (c.map (incident U Side.right.sign).chart) = c :=
    fun c h1 h2 => pocketPullback_map (s := .left) hU h1 h2
  have hjr : Measurable fun C : Curve => N3_2.joinRight (U, U₂ C) := hjM.comp hfM
  have hMgood : ∀ᵐ M ∂ν, FreeChord .right (U₂ M) ∧ N3_2.joinRight (U, U₂ M) = M := by
    have hset : MeasurableSet {M : Curve | FreeChord .right (U₂ M) ∧
        N3_2.joinRight (U, U₂ M) = M} :=
      (hfM (measurableSet_freeChord .right)).inter (measurableSet_eq_fun hjr measurable_id)
    rw [hν']
    refine (ae_map_iff hqm hset).2 (hc₁.mono fun c hc => ?_)
    rw [hreq c hc.1 hc.2.1]
    exact ⟨hc, hjeq c hc.2.1⟩
  have hset : MeasurableSet {C : Curve | N3_2.joinRight (U, U₂ C) = C ∧
      UpProps .right (p₁.wall .right) (U₂ C)} :=
    (measurableSet_eq_fun hjr measurable_id).inter (hfM (measurableSet_upProps .right _))
  have hwalk : ∀ᵐ M ∂ν,
      (κ M).map U₂ = (bufferedWalks k .right (p₁.wall .right) (U₂ M)).map Prod.fst ∧
      ∀ᵐ C ∂κ M, N3_2.joinRight (U, U₂ C) = C ∧ UpProps .right (p₁.wall .right) (U₂ C) := by
    filter_upwards [hMgood] with M hM
    have hM' : (U₂ M).map (incident U Side.right.sign).chart = M :=
      (hjeq _ hM.1.2.1).symm.trans hM.2
    obtain ⟨hfree, hpush⟩ := upWalk_push_pocket hk huR h73 hU hM.1
    rw [hM'] at hfree hpush
    have hκM : κ M = ((bufferedWalks k .right (p₁.wall .right) (U₂ M)).map Prod.fst).map
        fun c => c.map (incident U Side.right.sign).chart := by
      rw [hκ, hp₁w, upWalkCode_eq hk huR h73 hfree.1 hfree.2.1 hfree.2.2]
      exact hpush.symm
    have hl : ∀ᵐ c ∂(bufferedWalks k .right (p₁.wall .right) (U₂ M)).map Prod.fst,
        UpProps .right (p₁.wall .right) c :=
      (ae_map_iff measurable_fst.aemeasurable (measurableSet_upProps .right _)).2
        (bufferedWalks_upProps hk (hp₁v.1 .right) h73 hM.1)
    have hql : AEMeasurable (fun c : Curve => c.map (incident U Side.right.sign).chart)
        ((bufferedWalks k .right (p₁.wall .right) (U₂ M)).map Prod.fst) :=
      N17_2Chart.aemeasurable_map hK hq (hl.mono fun _ h => h.1.2.1.2.2)
    rw [hκM]
    constructor
    · rw [AEMeasurable.map_map_of_aemeasurable hfM.aemeasurable hql]
      exact (Measure.map_congr (hl.mono fun c h => hreq c h.1.1 h.1.2.1)).trans Measure.map_id
    · refine (ae_map_iff hql hset).2 (hl.mono fun c h => ?_)
      rw [hreq c h.1.1 h.1.2.1]
      exact ⟨hjeq c h.1.2.1, h⟩
  have hpair : Measurable fun z : Curve × Curve => (U₂ z.1, U₂ z.2) :=
    (hfM.comp measurable_fst).prodMk (hfM.comp measurable_snd)
  have hfst : (ν ⊗ₘ κ).map Prod.fst = ν := Measure.fst_compProd ν κ
  have hK'ν : ((ν ⊗ₘ κ).map fun z => (U₂ z.1, U₂ z.2)).map Prod.fst = ν.map U₂ := by
    have h1 : ((ν ⊗ₘ κ).map fun z => (U₂ z.1, U₂ z.2)).map Prod.fst =
        (ν ⊗ₘ κ).map (U₂ ∘ Prod.fst) := Measure.map_map measurable_fst hpair
    rw [h1, ← Measure.map_map hfM measurable_fst, hfst]
  have hνU : ν.map U₂ = p₁.ordinaryLaw k := by
    rw [hν', AEMeasurable.map_map_of_aemeasurable hfM.aemeasurable hqm]
    exact (Measure.map_congr (hc₁.mono fun c hc => hreq c hc.1 hc.2.1)).trans Measure.map_id
  have hsamp : Sampler sampleStage := (h73 .right (p.wall .right) huR).1
  have hLm : Measurable fun M : Curve => upWalkCode k hk.1 .right (p₁.wall .right, M) :=
    (measurable_upWalkCode hk.1 .right hsamp).comp measurable_prodMk_left
  have hgiven : Given ((ν ⊗ₘ κ).map fun z => (U₂ z.1, U₂ z.2)) Prod.fst Prod.snd
      (fun M => (bufferedWalks k .right (p₁.wall .right) M).map Prod.fst) := by
    have h1 : Given (ν ⊗ₘ κ) Prod.fst Prod.snd (fun M => κ M) := given_of_compProd
    have h3 : ∀ᵐ x ∂(ν ⊗ₘ κ), (κ x.1).map U₂ =
        upWalkCode k hk.1 .right (p₁.wall .right, U₂ x.1) := by
      refine ae_of_ae_map (p := fun M => (κ M).map U₂ =
        upWalkCode k hk.1 .right (p₁.wall .right, U₂ M)) measurable_fst.aemeasurable ?_
      rw [hfst]
      filter_upwards [hwalk, hMgood] with M hM hM'
      rw [hM.1, upWalkCode_eq hk (hp₁v.1 .right) h73 hM'.1.1 hM'.1.2.1 hM'.1.2.2]
    have h2 := given_transport h1 (Ψ := fun q : Curve × Curve => U₂ q.2)
      (hfM.comp measurable_snd) (g := U₂) hfM hLm
      (fun M => isProbabilityMeasure_upWalkCode hk.1 .right hsamp _) h3
    refine N20_0.given_kernel_congr
      (given_map_aem hpair.aemeasurable measurable_fst measurable_snd hLm h2) ?_
    rw [hK'ν, hνU]
    filter_upwards [hc₁] with M hM
    exact upWalkCode_eq hk (hp₁v.1 .right) h73 hM.1 hM.2.1 hM.2.2
  obtain ⟨-, hG'⟩ := hup p₁ .right hp₁v hp₁e hp₁r _
    ((Measure.isProbabilityMeasure_map_iff hpair.aemeasurable).2 inferInstance)
    (hK'ν.trans hνU) hgiven
  have hgood2 : ∀ᵐ z ∂(ν ⊗ₘ κ), N3_2.joinRight (U, U₂ z.1) = z.1 ∧
      N3_2.joinRight (U, U₂ z.2) = z.2 ∧ UpProps .right (p₁.wall .right) (U₂ z.2) := by
    have hE : MeasurableSet {z : Curve × Curve | N3_2.joinRight (U, U₂ z.1) = z.1 ∧
        N3_2.joinRight (U, U₂ z.2) = z.2 ∧ UpProps .right (p₁.wall .right) (U₂ z.2)} :=
      (measurable_fst (measurableSet_eq_fun hjr measurable_id)).inter (measurable_snd hset)
    refine (Measure.ae_compProd_iff hE).2 ?_
    filter_upwards [hMgood, hwalk] with M h1 h2
    exact h2.2.mono fun C hC => ⟨h1.2, hC⟩
  have hsnd : ∀ᵐ C ∂(ν ⊗ₘ κ).map Prod.snd,
      N3_2.joinRight (U, U₂ C) = C ∧ UpProps .right (p₁.wall .right) (U₂ C) :=
    (ae_map_iff measurable_snd.aemeasurable hset).2 (hgood2.mono fun _ h => h.2)
  refine ⟨hsnd, N20_0.given_kernel_congr (given_of_map_prod_bij hfM hjM hfM hjM
    (hgood2.mono fun _ h => h.1) (hgood2.mono fun _ h => h.2.1) hG') ?_⟩
  filter_upwards [hsnd] with C hC
  obtain ⟨hp₂v, hp₂e⟩ : (p₂ C).valid ∧ (p₂ C).endsOK := afterUp_good hp₁v hp₁e hp₁r hC.2
  obtain ⟨-, -, -, -, hmid₂⟩ := ordinaryLaw_of_n7_2 hp₂e (h72 (p₂ C) hp₂v)
  have hU2 : FreeChord .left (U₂ C) := hC.2.1
  have hq₂ := continuousOn_incident_free hU2.1 hU2.2.1 hU2.2.2
  have hc₂ : ∀ᵐ c ∂(p₂ C).ordinaryLaw k, FreeChord .left c :=
    hmid₂.mono fun c hc => freeChord_of_middle hc (show (p₂ C).required .left from Or.inl hp₁one)
  have hq₂m : AEMeasurable (fun c : Curve => c.map (incident (U₂ C) Side.left.sign).chart)
      ((p₂ C).ordinaryLaw k) :=
    N17_2Chart.aemeasurable_map hK hq₂ (hc₂.mono fun _ hc => hc.2.1.2.2)
  show (((p₂ C).ordinaryLaw k).map
      (fun c : Curve => c.map (incident (U₂ C) Side.left.sign).chart)).map
      (fun c : Curve => N3_2.joinRight (U, c)) =
    ((p₂ C).ordinaryLaw k).map (fun c : Curve => c.map
      ((incident U Side.right.sign).chart ∘ (incident (U₂ C) Side.left.sign).chart))
  rw [AEMeasurable.map_map_of_aemeasurable hjM.aemeasurable hq₂m]
  refine Measure.map_congr (hc₂.mono fun c hc => ?_)
  show N3_2.joinRight (U, c.map (incident (U₂ C) Side.left.sign).chart) = _
  rw [hjeq _ (freeChord_pocket hU2 hc).2.1,
    N17_2Chart.map_map hK hK hc.2.1.2.2 hq₂ (mapsTo_incident_free hU2) hq]

/-! ### 8. Both upward walks -/

/-- The profile left by two good upward walks and the geometry of the two walks. -/
theorem twoSide_facts {p : Profile} {uu : Curve × Curve}
    (hp : p.valid) (he : p.endsOK) (hone : p.one = none)
    (hL : UpProps .left (p.wall .left) uu.1)
    (hj : N3_2.joinRight (uu.1, readRight uu) = uu.2)
    (hR : UpProps .right ((p.afterUp .left (incident uu.1 Side.right.sign)
      (physRemaining .left (p.wall .left) uu.1)).wall .right) (readRight uu)) :
    let p₁ := p.afterUp .left (incident uu.1 Side.right.sign)
      (physRemaining .left (p.wall .left) uu.1)
    let p₂ := p₁.afterUp .right (incident (readRight uu) Side.left.sign)
      (physRemaining .right (p₁.wall .right) (readRight uu))
    p₂.wall .left = (physRemaining .left (p.wall .left) uu.1).inSide
      (incident (readRight uu) Side.left.sign) ∧
    p₂.valid ∧ p₂.one = none ∧ p₂.endsOK ∧
    (∀ s : Side, (p₂.wall s).bottom = 0 ∧ (p₂.wall s).top = 0 ∧
      ∀ x : ℝ, 0 ≤ x → (p₂.wall s).val x ≤ 0) ∧
    ((∀ s : Side, ∀ x : ℝ, 0 ≤ x → 0 ≤ (p.wall s).val x) →
      ∀ s : Side, ∀ x : ℝ, 0 ≤ x → (p₂.wall s).val x = 0) ∧
    uu.1.Simple ∧ halfChord uu.1 ∧ Disjoint uu.1.realTrace Side.right.ray ∧
    uu.2.Simple ∧ halfChord uu.2 ∧
    uu.2.trace ⊆ closure (onSphere (incident uu.1 Side.right.sign).dom) ∧
    Disjoint uu.1.openTrace uu.2.openTrace := by
  intro p₁ p₂
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hrL : p.required .left := Or.inl hone
  have hrR : p.required .right := Or.inl hone
  have hp₁one : p₁.one = none := hone
  have hU₁ : FreeChord .right uu.1 := hL.1
  have hU₂ : FreeChord .left (readRight uu) := hR.1
  obtain ⟨hp₁v, hp₁e⟩ : p₁.valid ∧ p₁.endsOK := afterUp_good hp he hrL hL
  obtain ⟨hp₂v, hp₂e⟩ : p₂.valid ∧ p₂.endsOK :=
    afterUp_good hp₁v hp₁e (show p₁.required .right from Or.inl hp₁one) hR
  have hp₁l : p₁.wall .left = physRemaining .left (p.wall .left) uu.1 :=
    Profile.afterUp_wall_self p .left _ _
  have hp₁w : p₁.wall .right = (p.wall .right).inSide (incident uu.1 Side.right.sign) :=
    (Profile.afterUp_wall_opp p .left _ _).trans (if_pos hrR)
  have hl : p₂.wall .left = (physRemaining .left (p.wall .left) uu.1).inSide
      (incident (readRight uu) Side.left.sign) := by
    rw [← hp₁l]
    exact (Profile.afterUp_wall_opp p₁ .right _ _).trans
      (if_pos (show p₁.required .left from Or.inl hp₁one))
  have hr : p₂.wall .right = physRemaining .right (p₁.wall .right) (readRight uu) :=
    Profile.afterUp_wall_self p₁ .right _ _
  have hw₁ : (physRemaining .left (p.wall .left) uu.1).valid := hL.2.1.1
  have ok₁ := hL.2.2
  have ok₂ : RemainingOK (p.wall .right) (physRemaining .right (p₁.wall .right) (readRight uu)) :=
    (remainingOK_inSide (hp.1 .right) hU₁).1 (by rw [← hp₁w]; exact hR.2.2)
  have heL := he .left hrL
  have heR := he .right hrR
  have hU2eq : uu.2 = (readRight uu).map (incident uu.1 Side.right.sign).chart :=
    hj.symm.trans (pocketTransport_eq (s := .left) hU₁.1 hU₁.2.1 hU₁.2.2 hU₂.2.1)
  have hsc := incident_stripChart_free hU₁.1 hU₁.2.1 hU₁.2.2
  obtain ⟨hs, hst, hfn, hop⟩ := map_ends_and_openTrace hK hU₂.2.1.2.2 hsc.1.1.2 hsc.2 hU₂.1
  have htr : uu.2.trace ⊆ closure (onSphere (incident uu.1 Side.right.sign).dom) := by
    rw [hU2eq, N4_1.trace_map_compact hK hU₂.2.1.2.2 hsc.1.1.2]
    rintro _ ⟨x, hx, rfl⟩
    exact ChartChoice.chart_mem_closure hsc (hU₂.2.1.2.2 hx)
  refine ⟨hl, hp₂v, hp₁one, hp₂e, fun s => ?_, fun hn s x hx => ?_, hU₁.1, hU₁.2.1, hU₁.2.2,
    by rw [hU2eq]; exact hs, ⟨?_, ?_, htr.trans (closure_mono (incident_dom_subset hU₁))⟩, htr, ?_⟩
  · cases s with
    | left =>
      rw [hl]
      refine ⟨ok₁.1 heL, (Wall.inSide_top_eq _ _).trans (ok₁.2.1 heL), fun x hx => ?_⟩
      obtain ⟨y, hy, e⟩ := inSide_val_exists hw₁ hU₂ hx
      rw [e]; exact ok₁.2.2.1 y hy
    | right =>
      rw [hr]; exact ⟨ok₂.1 heR, ok₂.2.1 heR, ok₂.2.2.1⟩
  · cases s with
    | left =>
      rw [hl]
      obtain ⟨y, hy, e⟩ := inSide_val_exists hw₁ hU₂ hx
      rw [e]; exact ok₁.2.2.2 (hn .left) y hy
    | right =>
      rw [hr]; exact ok₂.2.2.2 (hn .right) x hx
  · rw [hU2eq]; exact hst.trans ((congrArg _ hU₂.2.1.1).trans hsc.1.2.1)
  · rw [hU2eq]; exact hfn.trans ((congrArg _ hU₂.2.1.2.1).trans hsc.1.2.2)
  · have hbank : (incident uu.1 Side.right.sign).chart '' Side.left.physicalRay = uu.1.openTrace :=
      (incident_side_of_free hU₁.1 hU₁.2.1 hU₁.2.2).2.2.2.2.2.2.2.2
    rw [hU2eq, hop, ← hbank]
    refine disjoint_left.2 ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨w, hw, hwe⟩
    have hwt := N14_1.openTrace_subset_trace _ hw
    have hwx : w = realPt x :=
      hsc.2 (hU₂.2.1.2.2 hwt) (N9_8.realPt_mem_closure_half x) hwe
    exact disjoint_left.1 hU₂.2.2 (show realPt x ∈ (readRight uu).trace from hwx ▸ hwt) hx

set_option maxHeartbeats 1000000 in
/-- **Exchange of both upward walks** for a valid two-wall profile: given both walks, the middle
curve is the ordinary curve of the remaining profile, drawn in the composed pocket. -/
theorem twoSide_up_exchange {k : ℝ} {p : Profile}
    (hk : ordinary k) (hp : p.valid) (he : p.endsOK) (hone : p.one = none)
    (h72 : N7_2At k) (h73 : N7_3At k) (hup : UpExchangeAt k)
    (μ : Measure (Curve × (Curve × Curve))) (hμP : IsProbabilityMeasure μ)
    (hμfst : μ.map Prod.fst = p.ordinaryLaw k)
    (hG : Given μ Prod.fst Prod.snd (fun M =>
      ((bufferedWalks k .left (p.wall .left) M).map Prod.fst).prod
        ((bufferedWalks k .right (p.wall .right) M).map Prod.fst))) :
    let q₁ : Curve → Pocket := fun U_L => incident U_L Side.right.sign
    let p₁ : Curve → Profile := fun U_L =>
      p.afterUp .left (q₁ U_L) (physRemaining .left (p.wall .left) U_L)
    let U_R' : Curve × Curve → Curve := fun uu => readRight uu
    let q₂ : Curve × Curve → Pocket := fun uu => incident (U_R' uu) Side.left.sign
    let p₂ : Curve × Curve → Profile := fun uu =>
      (p₁ uu.1).afterUp .right (q₂ uu) (physRemaining .right ((p₁ uu.1).wall .right) (U_R' uu))
    (∀ᵐ uu ∂μ.map Prod.snd, UpProps .left (p.wall .left) uu.1 ∧
      N3_2.joinRight (uu.1, U_R' uu) = uu.2 ∧
      UpProps .right ((p₁ uu.1).wall .right) (U_R' uu)) ∧
    Given μ Prod.snd Prod.fst
      (fun uu => inChart ((q₁ uu.1).chart ∘ (q₂ uu).chart) ((p₂ uu).ordinaryLaw k)) := by
  intro q₁ p₁ U_R' q₂ p₂
  haveI : IsProbabilityMeasure μ := hμP
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hrL : p.required .left := Or.inl hone
  have hrR : p.required .right := Or.inl hone
  have huL : (p.wall .left).valid := hp.1 .left
  have huR : (p.wall .right).valid := hp.1 .right
  have hsamp : Sampler sampleStage := (h73 .left (p.wall .left) huL).1
  obtain ⟨-, -, -, -, hmid⟩ := ordinaryLaw_of_n7_2 he (h72 p hp)
  have hM_good : ∀ᵐ M ∂μ.map Prod.fst, FreeChord .left M ∧ FreeChord .right M := by
    rw [hμfst]
    exact hmid.mono fun M hM => ⟨freeChord_of_middle hM hrL, freeChord_of_middle hM hrR⟩
  let K₁ : Kernel Curve Curve :=
    ⟨fun M => upWalkCode k hk.1 .left (p.wall .left, M),
      (measurable_upWalkCode hk.1 .left hsamp).comp measurable_prodMk_left⟩
  let K₂ : Kernel (Curve × Curve) Curve :=
    ⟨fun MU => upWalkCode k hk.1 .right (p.wall .right, MU.1),
      (measurable_upWalkCode hk.1 .right hsamp).comp (measurable_const.prodMk measurable_fst)⟩
  haveI : IsMarkovKernel K₁ := ⟨fun M => isProbabilityMeasure_upWalkCode hk.1 .left hsamp _⟩
  haveI : IsMarkovKernel K₂ := ⟨fun MU => isProbabilityMeasure_upWalkCode hk.1 .right hsamp _⟩
  have hG₁ : Given μ Prod.fst Prod.snd (fun M => (K₁ M) ⊗ₘ (K₂.sectR M)) := by
    refine N20_0.given_kernel_congr hG ?_
    filter_upwards [hM_good] with M ⟨h1, h2⟩
    haveI : IsProbabilityMeasure (upWalkCode k hk.1 .right (p.wall .right, M)) :=
      isProbabilityMeasure_upWalkCode hk.1 .right hsamp _
    have e : K₂.sectR M = Kernel.const Curve (upWalkCode k hk.1 .right (p.wall .right, M)) :=
      Kernel.ext fun U => rfl
    rw [e, Measure.compProd_const]
    show _ = (upWalkCode k hk.1 .left (p.wall .left, M)).prod _
    rw [upWalkCode_eq hk huL h73 h1.1 h1.2.1 h1.2.2, upWalkCode_eq hk huR h73 h2.1 h2.2.1 h2.2.2]
  -- the first walk
  have hGL : Given μ Prod.fst (fun z => z.2.1) (fun M => K₁ M) :=
    given_transport hG₁ (Ψ := fun q : Curve × (Curve × Curve) => q.2.1)
      (measurable_fst.comp measurable_snd) (g := id) measurable_id (L := fun M => K₁ M)
      K₁.measurable (fun M => inferInstance)
      (Filter.Eventually.of_forall fun z => Measure.fst_compProd (K₁ z.1) (K₂.sectR z.1))
  have hJm : Measurable fun z : Curve × (Curve × Curve) => (z.1, z.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hJfst : (μ.map fun z => (z.1, z.2.1)).map Prod.fst = μ.map Prod.fst :=
    Measure.map_map measurable_fst hJm
  have hGJ : Given (μ.map fun z => (z.1, z.2.1)) Prod.fst Prod.snd
      (fun M => (bufferedWalks k .left (p.wall .left) M).map Prod.fst) := by
    refine N20_0.given_kernel_congr
      (given_map_aem hJm.aemeasurable measurable_fst measurable_snd K₁.measurable hGL) ?_
    rw [hJfst]
    filter_upwards [hM_good] with M hM
    exact upWalkCode_eq hk huL h73 hM.1.1 hM.1.2.1 hM.1.2.2
  obtain ⟨-, hUL⟩ := hup p .left hp he hrL _
    ((Measure.isProbabilityMeasure_map_iff hJm.aemeasurable).2 inferInstance)
    (hJfst.trans hμfst) hGJ
  have hG_U : Given μ (Prod.fst ∘ Prod.snd) Prod.fst
      (fun U_L => inChart (q₁ U_L).chart ((p₁ U_L).ordinaryLaw k)) :=
    given_of_map hJm.aemeasurable measurable_snd measurable_fst hUL
  obtain ⟨κ_M, hκM, hκae, hG_fib⟩ := given_compProd_swap (K₁ := K₁) (K₂ := K₂) hG₁ hG_U
  haveI := hκM
  have hUm : Measurable (Prod.fst ∘ Prod.snd : Curve × (Curve × Curve) → Curve) :=
    measurable_fst.comp measurable_snd
  have hUL_good : ∀ᵐ U_L ∂μ.map (Prod.fst ∘ Prod.snd), UpProps .left (p.wall .left) U_L := by
    have h1 := N1_1.ae_of_given hGL (E := {q : Curve × Curve | UpProps .left (p.wall .left) q.2})
      (measurable_snd (measurableSet_upProps .left (p.wall .left))) (by
        filter_upwards [hM_good] with M hM
        show ∀ᵐ U ∂upWalkCode k hk.1 .left (p.wall .left, M), UpProps .left (p.wall .left) U
        rw [upWalkCode_eq hk huL h73 hM.1.1 hM.1.2.1 hM.1.2.2]
        exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_upProps .left _)).2
          (bufferedWalks_upProps hk huL h73 hM.1))
    exact (ae_map_iff hUm.aemeasurable (measurableSet_upProps .left (p.wall .left))).2 h1
  have hfib : ∀ᵐ U_L ∂μ.map (Prod.fst ∘ Prod.snd),
      (∀ᵐ C ∂((κ_M U_L) ⊗ₘ (K₂.sectL U_L)).map Prod.snd,
        N3_2.joinRight (U_L, readRight (U_L, C)) = C ∧
          UpProps .right ((p₁ U_L).wall .right) (readRight (U_L, C))) ∧
      Given ((κ_M U_L) ⊗ₘ (K₂.sectL U_L)) Prod.snd Prod.fst (fun C =>
        inChart ((q₁ U_L).chart ∘ (q₂ (U_L, C)).chart) ((p₂ (U_L, C)).ordinaryLaw k)) := by
    filter_upwards [hκae, hUL_good] with U_L h1 h2
    exact up_fiber_left hk hp he hone h72 h73 hup h2 (κ := K₂.sectL U_L) (fun _ => rfl) h1
  -- the good set of pairs is Borel
  let c₁ : Curve × Curve → Wall := fun uu => inSideCode .right (p.wall .right, uu.1)
  have hc₁ : Measurable c₁ :=
    (measurable_inSideCode .right).comp (measurable_const.prodMk measurable_fst)
  let E : Set (Curve × Curve) := {uu | UpProps .left (p.wall .left) uu.1 ∧
    N3_2.joinRight (uu.1, readRight uu) = uu.2 ∧
    (c₁ uu, readRight uu) ∈ {q : Wall × Curve | FreeChord Side.right.opp q.2 ∧
      physDescribes .right q.1 q.2 (physRemaining .right q.1 q.2) ∧
      RemainingOK (p.wall .right) (physRemaining .right q.1 q.2)}}
  have hE : MeasurableSet E :=
    (measurable_fst (measurableSet_upProps .left (p.wall .left))).inter
      ((measurableSet_eq_fun (N3_2.measurable_joinRight.comp
          (measurable_fst.prodMk measurable_readRight)) measurable_snd).inter
        ((hc₁.prodMk measurable_readRight)
          (measurableSet_upProps_joint .right (p.wall .right))))
  have hc₁eq : ∀ uu : Curve × Curve, UpProps .left (p.wall .left) uu.1 →
      c₁ uu = (p₁ uu.1).wall .right ∧
        (p₁ uu.1).wall .right = (p.wall .right).inSide (incident uu.1 Side.right.sign) :=
    fun uu h => by
      have h1 : (p₁ uu.1).wall .right = (p.wall .right).inSide (incident uu.1 Side.right.sign) :=
        (Profile.afterUp_wall_opp p .left _ _).trans (if_pos hrR)
      exact ⟨(inSideCode_eq huR h.1.1 h.1.2.1 h.1.2.2).trans h1.symm, h1⟩
  have hEiff : ∀ uu : Curve × Curve, uu ∈ E ↔ UpProps .left (p.wall .left) uu.1 ∧
      N3_2.joinRight (uu.1, readRight uu) = uu.2 ∧
      UpProps .right ((p₁ uu.1).wall .right) (readRight uu) := fun uu => by
    refine and_congr_right fun hL => and_congr_right fun _ => ?_
    obtain ⟨e1, e2⟩ := hc₁eq uu hL
    show (FreeChord Side.right.opp (readRight uu) ∧
      physDescribes .right (c₁ uu) (readRight uu) (physRemaining .right (c₁ uu) (readRight uu)) ∧
      RemainingOK (p.wall .right) (physRemaining .right (c₁ uu) (readRight uu))) ↔ _
    rw [e1]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [e2]
    exact (remainingOK_inSide huR hL.1).symm
  have hEae : ∀ᵐ uu ∂μ.map Prod.snd, uu ∈ E := by
    refine (ae_map_iff measurable_snd.aemeasurable hE).2 ?_
    exact N1_1.ae_of_given hG_fib (E := {q : Curve × (Curve × Curve) | (q.1, q.2.2) ∈ E})
      ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hE) (by
        filter_upwards [hfib, hUL_good] with U_L h1 h2
        exact ae_of_ae_map (p := fun C => (U_L, C) ∈ E) measurable_snd.aemeasurable
          (h1.1.mono fun C hC => (hEiff (U_L, C)).2 ⟨h2, hC⟩))
  -- a Borel version of the final kernel
  let κ₀ : Kernel (Curve × Curve) Curve :=
    ⟨fun uu => twoWallOrdCode k hk.1
        (inSideCode .left (remCode .left (p.wall .left, uu.1), readRight uu),
          remCode .right (c₁ uu, readRight uu)),
      (measurable_twoWallOrdCode hk.1 hsamp).comp
        (((measurable_inSideCode .left).comp (((measurable_remCode .left).comp
            (measurable_const.prodMk measurable_fst)).prodMk measurable_readRight)).prodMk
          ((measurable_remCode .right).comp (hc₁.prodMk measurable_readRight)))⟩
  haveI : IsFiniteKernel κ₀ :=
    ⟨1, ENNReal.one_lt_top, fun uu => normalize_univ_le _⟩
  have hcode : Measurable fun uu => (κ₀ uu).map fun c => compositeTransport (uu, c) :=
    measurable_kernel_map_fun κ₀ measurable_compositeTransport
  have hker : ∀ uu ∈ E, (κ₀ uu).map (fun c => compositeTransport (uu, c)) =
        inChart ((q₁ uu.1).chart ∘ (q₂ uu).chart) ((p₂ uu).ordinaryLaw k) ∧
      IsProbabilityMeasure (inChart ((q₁ uu.1).chart ∘ (q₂ uu).chart)
        ((p₂ uu).ordinaryLaw k)) := fun uu huu => by
    obtain ⟨hL, hj, hR⟩ := (hEiff uu).1 huu
    obtain ⟨hl, hp₂v, hp₂one, hp₂e, -⟩ := twoSide_facts hp he hone hL hj hR
    have hU₁ : FreeChord .right uu.1 := hL.1
    have hU₂ : FreeChord .left (readRight uu) := hR.1
    have hq₁ := continuousOn_incident_free hU₁.1 hU₁.2.1 hU₁.2.2
    have hq₂ := continuousOn_incident_free hU₂.1 hU₂.2.1 hU₂.2.2
    have hm₂ := mapsTo_incident_free hU₂
    obtain ⟨-, -, -, hprob, hmid₂⟩ := ordinaryLaw_of_n7_2 hp₂e (h72 (p₂ uu) hp₂v)
    have hc : ∀ᵐ c ∂(p₂ uu).ordinaryLaw k, FreeChord .left c :=
      hmid₂.mono fun c hc => freeChord_of_middle hc (show (p₂ uu).required .left from Or.inl hp₂one)
    have hκ : κ₀ uu = (p₂ uu).ordinaryLaw k := by
      have e1 : inSideCode .left (remCode .left (p.wall .left, uu.1), readRight uu) =
          (p₂ uu).wall .left := by
        rw [remCode_eq_physRemaining hL.1.1 hL.1.2.1 hL.1.2.2 hL.2.1,
          inSideCode_eq hL.2.1.1 hU₂.1 hU₂.2.1 hU₂.2.2]
        exact hl.symm
      have e2 : remCode .right (c₁ uu, readRight uu) = (p₂ uu).wall .right := by
        rw [(hc₁eq uu hL).1, remCode_eq_physRemaining hR.1.1 hR.1.2.1 hR.1.2.2 hR.2.1]
        exact (Profile.afterUp_wall_self (p₁ uu.1) .right _ _).symm
      show twoWallOrdCode k hk.1 (_, _) = _
      rw [e1, e2]
      exact twoWallOrdCode_eq hk hsamp hp₂v hp₂e hp₂one
    constructor
    · rw [hκ]
      refine Measure.map_congr (hc.mono fun c hc => ?_)
      show N3_2.joinRight (uu.1, joinLeft (readRight uu, c)) = c.map ((q₁ uu.1).chart ∘ (q₂ uu).chart)
      have h1 : joinLeft (readRight uu, c) = c.map (incident (readRight uu) Side.left.sign).chart :=
        pocketTransport_eq (s := .right) hU₂.1 hU₂.2.1 hU₂.2.2 hc.2.1
      have h2 : N3_2.joinRight (uu.1, c.map (incident (readRight uu) Side.left.sign).chart) =
          (c.map (incident (readRight uu) Side.left.sign).chart).map
            (incident uu.1 Side.right.sign).chart :=
        pocketTransport_eq (s := .left) hU₁.1 hU₁.2.1 hU₁.2.2 (freeChord_pocket hU₂ hc).2.1
      rw [h1, h2, N17_2Chart.map_map hK hK hc.2.1.2.2 hq₂ hm₂ hq₁]
    · have hm : AEMeasurable (fun c : Curve => c.map ((q₁ uu.1).chart ∘ (q₂ uu).chart))
          ((p₂ uu).ordinaryLaw k) :=
        N17_2Chart.aemeasurable_map hK (hq₁.comp hq₂ hm₂) (hc.mono fun _ h => h.2.1.2.2)
      exact (Measure.isProbabilityMeasure_map_iff hm).2 hprob
  exact ⟨hEae.mono fun uu h => (hEiff uu).1 h, given_of_disintegrate_snd hG_fib
    (hcode.aemeasurable.congr (hEae.mono fun uu h => (hker uu h).1))
    (hEae.mono fun uu h => (hker uu h).2) (hfib.mono fun _ h => h.2)⟩

end IGBlueprint.Lib.N7_4
