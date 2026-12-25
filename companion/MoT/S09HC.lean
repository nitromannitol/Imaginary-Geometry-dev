import IGBlueprint.Lib.N80_1ZClkB
import MoT.S09HB
import MoT.S09HA

/-!
# Piece 9h, part C: the pieces of one ray

`thick_piece`: without collisions the slit plane is one piece, with the chart `slitMap ∘ log`.
`gap_piece`: with collisions the component of each gap is a piece; its left bank opens at the time of the closing contact.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_7Fin (slit)
open InteractingSLE.WangWu (jordanIn)
open scoped Real

namespace MoT.S09H

open Anc8 S08C S08D S08S1 Sk09

/-! ### Components under a homeomorphism -/

theorem isComp_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {g : Y → X} {A V : Set X} (hf : ContinuousOn f A)
    (hg : ContinuousOn g (f '' A)) (hgf : ∀ x ∈ A, g (f x) = x) (h : IsComp A V) : IsComp (f '' A) (f '' V) := by
  obtain ⟨z, hz, rfl⟩ := h
  refine ⟨f z, mem_image_of_mem f hz, Subset.antisymm (hf.image_connectedComponentIn_subset hz) fun y hy => ?_⟩
  have h1 := hg.image_connectedComponentIn_subset (mem_image_of_mem f hz) (mem_image_of_mem g hy)
  have h2 : g '' (f '' A) = A := by
    rw [image_image]; exact (image_congr hgf).trans (image_id' A)
  rw [h2, hgf z hz] at h1
  obtain ⟨x, hx, rfl⟩ := connectedComponentIn_subset _ _ hy
  rw [hgf x hx] at h1
  exact ⟨x, h1, rfl⟩

theorem slitPlane_eq (a : PlaneRay) : S08G.slitPlane a = Inv.inv '' slit a := by
  ext z
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨z⁻¹, fun h => h.elim (fun h => h0 (inv_eq_zero.1 h)) h1, inv_inv z⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨inv_ne_zero fun h => hw (Or.inl h), by rw [inv_inv]; exact fun h => hw (Or.inr h)⟩

theorem slit_eq_inv (a : PlaneRay) : slit a = Inv.inv '' S08G.slitPlane a := by
  rw [slitPlane_eq, image_image]; simp

theorem comp_plane {a : PlaneRay} {V : Set ℂ} (h : IsComp (slit a) V) : IsComp (S08G.slitPlane a) (Inv.inv '' V) := by
  rw [slitPlane_eq]
  refine isComp_image (g := Inv.inv) (continuousOn_inv₀.mono fun z hz h0 => hz (Or.inl h0)) (continuousOn_inv₀.mono ?_) (fun z _ => inv_inv z) h
  rw [← slitPlane_eq]; exact fun z hz => hz.1

theorem comp_slit {a : PlaneRay} {V : Set ℂ} (h : IsComp (S08G.slitPlane a) V) : IsComp (slit a) (Inv.inv '' V) := by
  rw [slit_eq_inv]
  refine isComp_image (g := Inv.inv) (continuousOn_inv₀.mono fun z hz => hz.1) (continuousOn_inv₀.mono ?_) (fun z _ => inv_inv z) h
  rw [← slit_eq_inv]; exact fun z hz h0 => hz (Or.inl h0)

/-- The inverse of a coordinate of a wall. -/
theorem exists_inverse {x : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (ha : StrictAntiOn x I) (ho : x '' I = univ) :
    ∃ r : ℝ → ℝ, StrictAnti r ∧ Continuous r ∧ range r = I ∧ ∀ t, x (r t) = t := by
  have h1 : ∀ t : ℝ, ∃ u ∈ I, x u = t := fun t => by
    have : t ∈ x '' I := ho ▸ mem_univ t
    exact this
  choose r hr hx using h1
  have hm : StrictAnti r := fun t t' h => (ha.lt_iff_gt (hr t) (hr t')).1 (by rw [hx, hx]; exact h)
  have hR : range r = I := Subset.antisymm (range_subset_iff.2 hr) fun u hu => ⟨x u, ha.injOn (hr _) hu (hx _)⟩
  refine ⟨r, hm, ?_, hR, hx⟩
  have m2 : StrictMono fun t => r (-t) := fun t t' h => hm (neg_lt_neg h)
  have hR2 : range (fun t => r (-t)) = I := by rw [← hR]; exact (Equiv.neg ℝ).surjective.range_comp r
  have h2 : Continuous fun t => r (-t) := (m2.isEmbedding_of_ordConnected (hR2 ▸ hI)).continuous
  have h3 : r = (fun t => r (-t)) ∘ fun t => -t := funext fun t => by simp
  rw [h3]; exact h2.comp continuous_neg

section
variable {a : PlaneRay} {τ : ℝ → ℝ} (c : Clock a τ)
include c

theorem comp_sphere {V : Set ℂ} (h : IsComp (S08G.slitPlane a) V) : IsComp (slitReg (inwardCurve a)) (pt '' V) := by
  have h0 := slitReg_inward c
  rw [h0]
  exact isComp_image (g := value) OnePoint.continuous_coe.continuousOn (h0 ▸ continuousOn_value pole_notMem_slitReg) (fun _ _ => rfl) h

theorem comp_of_sphere {U : Region} (h : IsComp (slitReg (inwardCurve a)) U) : ∃ V, IsComp (S08G.slitPlane a) V ∧ U = pt '' V := by
  have h0 := slitReg_inward c
  have h1 : value '' slitReg (inwardCurve a) = S08G.slitPlane a := by
    rw [h0, image_image]; exact (image_congr fun _ _ => rfl).trans (image_id _)
  have h2 : ∀ x ∈ slitReg (inwardCurve a), pt (value x) = x := fun x hx => by
    rw [h0] at hx; obtain ⟨z, -, rfl⟩ := hx; rfl
  refine ⟨value '' U, h1 ▸ isComp_image (g := pt) (continuousOn_value pole_notMem_slitReg) OnePoint.continuous_coe.continuousOn h2 h, ?_⟩
  obtain ⟨z, -, rfl⟩ := h
  rw [image_image]
  exact ((image_congr fun x hx => h2 x (connectedComponentIn_subset _ _ hx)).trans (image_id' _)).symm

/-! ### The time as a function of the coordinate -/

theorem image_clock {s s' : ℝ} (h : s < s') : τ '' Ioo s s' = Ioo (τ s') (τ s) := by
  refine Subset.antisymm ?_ (intermediate_value_Ioo' h.le c.cont.continuousOn)
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨c.anti ht.2, c.anti ht.1⟩

theorem clock_mem (s : ℝ) : τ s ∈ Ioo (0 : ℝ) 1 := c.range ▸ mem_range_self s

/-- **Without collisions the slit plane is one piece.** -/
theorem thick_piece {ψ : ℂ → ℂ} {x₁ x₂ : ℝ → ℝ} (hψ : S08G.SlitChart a ψ) (hw : S08G.Walls a ψ x₁ x₂) :
    ∃ w, StripPiece (inwardCurve a) ψ (S08G.slitPlane a) (fun _ => 0) (fun _ => 1) w := by
  obtain ⟨r₁, a1, b1, d1, e1⟩ := exists_inverse ordConnected_univ (hw.run₁.anti.strictAntiOn univ) (by rw [image_univ, hw.run₁.onto.range_eq])
  obtain ⟨r₂, a2, b2, d2, e2⟩ := exists_inverse ordConnected_univ (hw.run₂.anti.strictAntiOn univ) (by rw [image_univ, hw.run₂.onto.range_eq])
  have hconn : IsConnected (S08G.slitPlane a) := by
    rw [← hψ.bij.image_eq]
    refine IsConnected.image ⟨⟨(1 : ℝ) * Complex.I, S08G.mem_S.2 ?_⟩, ?_⟩ _ hψ.diff.continuousOn
    · simp only [Complex.ofReal_one, one_mul, Complex.I_im]; exact ⟨one_pos, by linarith [Real.pi_gt_three]⟩
    · have : S = Complex.im ⁻¹' Ioo 0 π := by ext z; exact S08G.mem_S
      rw [this]; exact ((convex_Ioo 0 π).linear_preimage Complex.imLm).isPreconnected
  have hcomp : IsComp (S08G.slitPlane a) (S08G.slitPlane a) := by
    obtain ⟨z, hz⟩ := hconn.nonempty
    exact ⟨z, hz, (hconn.isPreconnected.connectedComponentIn hz).symm⟩
  have hR : ∀ r : ℝ → ℝ, range r = univ → range (τ ∘ r) = Ioo (0 : ℝ) 1 := fun r hr => by rw [range_comp, hr, image_univ, c.range]
  refine ⟨fun s => s.select (τ ∘ r₂) (τ ∘ r₁), ⟨hψ.diff, hψ.bij, comp_sphere c hcomp, ?_, ?_, ?_, fun _ => le_rfl, fun _ => le_rfl, ?_, ?_, ?_⟩⟩
  · rintro (_ | _)
    exacts [c.anti.comp a2, c.anti.comp a1]
  · rintro (_ | _)
    exacts [c.cont.comp b2, c.cont.comp b1]
  · rintro (_ | _)
    exacts [hR _ d2, hR _ d1]
  · rintro (_ | _) x
    · have h1 := hw.up (r₂ x)
      rw [e2] at h1
      show Tendsto _ (edge x π) (𝓝 ((inwardCurve a).run (τ (r₂ x))))
      rw [c.run]; exact (OnePoint.continuous_coe.tendsto _).comp h1
    · have h1 := hw.low (r₁ x)
      rw [e1] at h1
      show Tendsto _ (edge x 0) (𝓝 ((inwardCurve a).run (τ (r₁ x))))
      rw [c.run]; exact (OnePoint.continuous_coe.tendsto _).comp h1
  · intro s; rw [c.zero]; exact (OnePoint.continuous_coe.tendsto _).comp hψ.neg
  · intro s; rw [c.one]
    exact N24_5Ray.tendsto_pt_cobounded.comp (by rw [Metric.cobounded_eq_cocompact]; exact hψ.pos)

/-- **A lens chart gives a piece**, if its image is a component. -/
theorem lens_piece {l : ℝ → ℂ} (he : ∀ t, Complex.exp (l t) = a.η t) {s₀ u₀ s₁ u₁ : ℝ} (hs : s₀ < s₁) (hu : u₀ < u₁)
    (h0 : (u₀, s₀) ∈ contactPairs l) (h1 : (u₁, s₁) ∈ contactPairs l) {Ψ : ℂ → ℂ} {x₁ x₂ : ℝ → ℝ} (ch : LensChart l s₀ u₀ s₁ u₁ Ψ x₁ x₂)
    (hU : IsComp (S08G.slitPlane a) ((fun z => Complex.exp (Ψ z)) '' S)) :
    ∃ w, StripPiece (inwardCurve a) (fun z => Complex.exp (Ψ z)) ((fun z => Complex.exp (Ψ z)) '' S)
      (fun s => s.select (τ u₁) (τ s₁)) (fun s => s.select (τ u₀) (τ s₀)) w := by
  obtain ⟨r₁, a1, b1, d1, e1⟩ := exists_inverse ordConnected_Ioo ch.run₁.anti ch.run₁.onto
  obtain ⟨r₂, a2, b2, d2, e2⟩ := exists_inverse ordConnected_Ioo ch.run₂.anti ch.run₂.onto
  have m1 : ∀ x, r₁ x ∈ Ioo s₀ s₁ := fun x => d1 ▸ mem_range_self x
  have m2 : ∀ x, r₂ x ∈ Ioo u₀ u₁ := fun x => d2 ▸ mem_range_self x
  have en : ∀ t, Complex.exp (-l t) = (a.η t)⁻¹ := fun t => by rw [Complex.exp_neg, he]
  have lim : ∀ {F : Filter ℂ} {p : ℂ}, Tendsto Ψ F (𝓝 p) → Tendsto (fun z => pt (Complex.exp (Ψ z))) F (𝓝 (pt (Complex.exp p))) :=
    fun h => ((OnePoint.continuous_coe.comp Complex.continuous_exp).tendsto _).comp h
  have p0 : a.η u₀ = a.η s₀ := pair_eta he h0
  have p1 : a.η u₁ = a.η s₁ := pair_eta he h1
  refine ⟨fun s => s.select (τ ∘ r₂) (τ ∘ r₁), ⟨ch.diff.cexp, ch.inj.bijOn_image, comp_sphere c hU, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro (_ | _)
    exacts [c.anti.comp a2, c.anti.comp a1]
  · rintro (_ | _)
    exacts [c.cont.comp b2, c.cont.comp b1]
  · rintro (_ | _)
    · show range (τ ∘ r₂) = Ioo (τ u₁) (τ u₀)
      rw [range_comp, d2, image_clock c hu]
    · show range (τ ∘ r₁) = Ioo (τ s₁) (τ s₀)
      rw [range_comp, d1, image_clock c hs]
  · rintro (_ | _)
    exacts [(clock_mem c _).1.le, (clock_mem c _).1.le]
  · rintro (_ | _)
    exacts [(clock_mem c _).2.le, (clock_mem c _).2.le]
  · rintro (_ | _) x
    · have h2 := lim (ch.up _ (m2 x))
      rw [e2, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, en] at h2
      show Tendsto _ (edge x π) (𝓝 ((inwardCurve a).run (τ (r₂ x))))
      rw [c.run]; exact h2
    · have h2 := lim (ch.low _ (m1 x))
      rw [e1, en] at h2
      show Tendsto _ (edge x 0) (𝓝 ((inwardCurve a).run (τ (r₁ x))))
      rw [c.run]; exact h2
  · have h2 := lim ch.neg
    rw [en] at h2
    rintro (_ | _)
    · show Tendsto _ _ (𝓝 ((inwardCurve a).run (τ u₁)))
      rw [c.run, p1]; exact h2
    · show Tendsto _ _ (𝓝 ((inwardCurve a).run (τ s₁)))
      rw [c.run]; exact h2
  · have h2 := lim ch.pos
    rw [en] at h2
    rintro (_ | _)
    · show Tendsto _ _ (𝓝 ((inwardCurve a).run (τ u₀)))
      rw [c.run, p0]; exact h2
    · show Tendsto _ _ (𝓝 ((inwardCurve a).run (τ s₀)))
      rw [c.run]; exact h2

end

/-! ### All lifts give the same charts -/

theorem consecutive_shift {l : ℝ → ℂ} (n : ℂ) {s₀ u₀ s₁ u₁ : ℝ} (h : Consecutive (fun t => l t + n) s₀ u₀ s₁ u₁) :
    Consecutive l s₀ u₀ s₁ u₁ := by
  have e : contactPairs (fun t => l t + n) = contactPairs l := by
    ext x
    show l x.1 + n = l x.2 + n + 2 * π * Complex.I ↔ l x.1 = l x.2 + 2 * π * Complex.I
    rw [add_right_comm, add_left_inj]
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [e] at h1 h2 h4
  exact ⟨h1, h2, h3, h4⟩

theorem lens_shift {l : ℝ → ℂ} (n : ℤ) {s₀ u₀ s₁ u₁ : ℝ} {Ψ : ℂ → ℂ} {x₁ x₂ : ℝ → ℝ}
    (h : LensChart (fun t => l t + n * (2 * π * Complex.I)) s₀ u₀ s₁ u₁ Ψ x₁ x₂) :
    LensChart l s₀ u₀ s₁ u₁ (fun z => Ψ z + n * (2 * π * Complex.I)) x₁ x₂ := by
  have e : ∀ z, Complex.exp (Ψ z + n * (2 * π * Complex.I)) = Complex.exp (Ψ z) := fun z => by
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have lim : ∀ {F : Filter ℂ} {p q : ℂ}, p + n * (2 * π * Complex.I) = q → Tendsto Ψ F (𝓝 p) →
      Tendsto (fun z => Ψ z + n * (2 * π * Complex.I)) F (𝓝 q) := fun h1 h2 => h1 ▸ h2.add_const _
  exact ⟨h.diff.add_const _, by simpa only [e] using h.inj, h.run₁, h.run₂, fun s hs => lim (by ring) (h.low s hs),
    fun u hu => lim (by ring) (h.up u hu), lim (by ring) h.neg, lim (by ring) h.pos⟩

end MoT.S09H
