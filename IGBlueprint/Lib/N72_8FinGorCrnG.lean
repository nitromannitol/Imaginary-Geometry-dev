import IGBlueprint.Lib.N72_8FinGorCrnF
import IGBlueprint.Lib.N72_8FinGorGlu

/-!
# Node 72.8, `GoCorner`: an edge walk seen in a plane

`Cut`: a piece of a simple curve in a map, with its clock. `mk_look`: the image of a piece of an edge walk through the corner, in a map which is conformal near `-1`, has a `Look`.
`start_line`: until the corner this image is a line piece.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (clean)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N72_7Fin (edgeSteps real_inj)

/-- **The piece `[m, n]` of `A` in the map `F`** is the curve `Z`, with the clock `κ`. -/
structure Cut (A : Curve) (m n : ℝ) (F : SphereMap) (Z : Curve) (κ : ℝ → ℝ) : Prop where
  lt : m < n
  hm : 0 ≤ m
  hn : n ≤ 1
  cont : ContinuousOn κ (Icc m n)
  mono : StrictMonoOn κ (Icc m n)
  zero : κ m = 0
  one : κ n = 1
  run : ∀ s ∈ Icc m n, Z.run (κ s) = F (A.run s)
  part : ∀ q ∈ Icc m n, ∀ s ∈ Icc q n, Z.part (κ q) (κ s) = (A.part q s).map F
  simple : Z.Simple

theorem exists_cut {A : Curve} {m n : ℝ} {F : SphereMap} (hA : A.Simple) (hmn : m < n) (hm : 0 ≤ m) (hn : n ≤ 1) (hF : ContinuousOn F (A.run '' Icc m n))
    (hi : InjOn F (A.run '' Icc m n)) : ∃ Z κ, Cut A m n F Z κ := by
  have ht : (A.part m n).trace = A.run '' Icc m n := N15_1.trace_part A hm hmn.le hn
  have hmI : m ∈ unitInterval := ⟨hm, hmn.le.trans hn⟩
  have hnI : n ∈ unitInterval := ⟨hm.trans hmn.le, hn⟩
  have hne : ∃ t ∈ unitInterval, A.run t ≠ A.run 0 := ⟨1, ⟨zero_le_one, le_rfl⟩, fun h => one_ne_zero (hA ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ h)⟩
  obtain ⟨τ, hτ⟩ := N57_2Fin.exists_rest hne hmI hnI hmn
  rw [← ht] at hF hi
  obtain ⟨σ, hσ⟩ := N47_2Fin.exists_seen hF hi
  have hmem : ∀ o ∈ Icc m n, τ o ∈ unitInterval := fun o ho => ⟨by rw [← hτ.zero]; exact hτ.mono.monotoneOn ⟨le_rfl, hmn.le⟩ ho ho.1, by
    rw [← hτ.one]; exact hτ.mono.monotoneOn ho ⟨hmn.le, le_rfl⟩ ho.2⟩
  have hrun : ∀ s ∈ Icc m n, ((A.part m n).map F).run (σ (τ s)) = F (A.run s) := fun s hs => by rw [hσ.run _ (hmem s hs), hτ.run s hs]
  have hc : ContinuousOn (σ ∘ τ) (Icc m n) := hσ.cont.comp_continuousOn hτ.cont
  have h0 : (σ ∘ τ) m = 0 := by show σ (τ m) = 0; rw [hτ.zero, hσ.zero]
  have h1 : (σ ∘ τ) n = 1 := by show σ (τ n) = 1; rw [hτ.one, hσ.one]
  refine ⟨(A.part m n).map F, σ ∘ τ, hmn, hm, hn, hc, fun a ha b hb h => hσ.mono (hmem a ha) (hmem b hb) (hτ.mono ha hb h), h0, h1, hrun, fun q hq w hw => ?_, ?_⟩
  · have hw' : w ∈ Icc m n := ⟨hq.1.trans hw.1, hw.2⟩
    show ((A.part m n).map F).part (σ (τ q)) (σ (τ w)) = _
    rw [hσ.part (hmem q hq) (hmem w hw') (hτ.mono.monotoneOn hq hw' hw.1)]
    congr 1
    exact hτ.part hq hw' hw.1
  · have hs : ∀ u ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc m n, (σ ∘ τ) s = u := fun u hu => by
      have := intermediate_value_Icc hmn.le hc
      rw [h0, h1] at this
      exact this hu
    intro u hu u' hu' e
    obtain ⟨s, hs1, rfl⟩ := hs u hu
    obtain ⟨s', hs2, rfl⟩ := hs u' hu'
    have e' : F (A.run s) = F (A.run s') := (hrun s hs1).symm.trans (Eq.trans e (hrun s' hs2))
    rw [ht] at hi
    rw [hA ⟨hm.trans hs1.1, hs1.2.trans hn⟩ ⟨hm.trans hs2.1, hs2.2.trans hn⟩ (hi ⟨s, hs1, rfl⟩ ⟨s', hs2, rfl⟩ e')]

theorem Cut.inside {A : Curve} {m n : ℝ} {F : SphereMap} {Z : Curve} {κ : ℝ → ℝ} (c : Cut A m n F Z κ) {s : ℝ} (hs : s ∈ Ioo m n) : κ s ∈ Ioo (0 : ℝ) 1 :=
  ⟨by rw [← c.zero]; exact c.mono ⟨le_rfl, c.lt.le⟩ (Ioo_subset_Icc_self hs) hs.1, by rw [← c.one]; exact c.mono (Ioo_subset_Icc_self hs) ⟨c.lt.le, le_rfl⟩ hs.2⟩

variable {C : Set Sample} {p : ConeProfile} {x : DiskPair} {X : Curve} {t t₀ h : ℝ} {f : SphereMap} {a : ℂ → ℝ} {A : Curve} {G : HField} {l v₀ w r : ℝ}

namespace Edge

theorem at_v (E : Edge C p x X t t₀ h f a A G l v₀ w r) : A.run v₀ = realPt (-1) := by
  rw [← N60_4Fin.part_finish A 0 v₀, E.line, N72_7Fin.line_finish]

/-- Before the corner the walk is on the line, between `-1` and `0`. -/
theorem on_line (E : Edge C p x X t t₀ h f a A G l v₀ w r) {s : ℝ} (hs : s ∈ Icc 0 v₀) : ∃ u ∈ Icc (-1 : ℝ) 0, A.run s = realPt u := by
  have h1 : A.run s ∈ (A.part 0 v₀).trace := by rw [N15_1.trace_part A le_rfl E.hv.1.le E.hv.2.le]; exact ⟨s, hs, rfl⟩
  rw [E.line, N62_7Fin.Slit.line_trace, uIcc_of_ge (by norm_num)] at h1
  obtain ⟨u, hu, e⟩ := h1
  exact ⟨u, hu, e.symm⟩

theorem line_at (E : Edge C p x X t t₀ h f a A G l v₀ w r) {u : ℝ} (hu : u ∈ Ioc (-1 : ℝ) 0) : ∃ s ∈ Ico 0 v₀, A.run s = realPt u := by
  have h1 : realPt u ∈ (A.part 0 v₀).trace := by
    rw [E.line, N62_7Fin.Slit.line_trace, uIcc_of_ge (by norm_num)]; exact ⟨u, Ioc_subset_Icc_self hu, rfl⟩
  rw [N15_1.trace_part A le_rfl E.hv.1.le E.hv.2.le] at h1
  obtain ⟨s, hs, e⟩ := h1
  refine ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 fun h => ?_⟩, e⟩
  rw [h, E.at_v] at e
  linarith [real_inj e, hu.1]

/-- **The walk in a plane.** -/
theorem mk_look (E : Edge C p x X t t₀ h f a A G l v₀ w r) {φ : ℂ → ℂ} {α : ℂ → ℝ} {ρ : ℝ} {W : Window} {g : Fld W} {ht : ℝ → ℝ} {m n : ℝ} {F : SphereMap} {Z : Curve}
    {κ : ℝ → ℝ} (c : Cut A m n F Z κ) (hmv : m < v₀) (hvn : v₀ < n) (hF : ∀ z ∈ ball ((-1 : ℝ) : ℂ) ρ, 0 ≤ z.im → F (pt z) = pt (φ z)) (hρ : 0 < ρ)
    (diff : DifferentiableOn ℂ φ (ball ((-1 : ℝ) : ℂ) ρ)) (inj : InjOn φ (ball ((-1 : ℝ) : ℂ) ρ)) (cj : ∀ z ∈ ball ((-1 : ℝ) : ℂ) ρ, φ (conj z) = conj (φ z))
    (up : ∀ z ∈ ball ((-1 : ℝ) : ℂ) ρ, z ∈ H → φ z ∈ H ∧ φ z ∈ points W) (mono : StrictMonoOn (fun u : ℝ => (φ u).re) (Ioo (-1 - ρ) (-1 + ρ)))
    (at_ : φ ((-1 : ℝ) : ℂ) = ((-1 : ℝ) : ℂ)) (lift : Lift (ball ((-1 : ℝ) : ℂ) ρ ∩ H) φ α) (flat : Tendsto α (𝓝[H] ((-1 : ℝ) : ℂ)) (𝓝 0))
    (fld : restrictField (win (H ∩ ball ((-1 : ℝ) : ℂ) ρ)) G = coordField (win (H ∩ ball ((-1 : ℝ) : ℂ) ρ)) φ α (chi (dual p.K)) g)
    (val : ∀ᶠ u : ℝ in 𝓝[≠] (-1), (clean (edgeSteps (dual p.K) h)).value u = ht (φ u).re) :
    ∃ ε, Look C (dual p.K) (π / 2) ht g Z .left (κ v₀) (-1) A (clean (edgeSteps (dual p.K) h)) G φ α v₀ (-1) ρ ε κ := by
  have h1 : ∀ᶠ s in 𝓝 v₀, A.run s ∈ (fun z => pt z) '' ball ((-1 : ℝ) : ℂ) ρ := by
    refine (N17_2Window.continuous_run A).continuousAt.eventually ?_
    rw [E.at_v]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds (mem_image_of_mem _ (mem_ball_self hρ))
  obtain ⟨d, hd, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (Ioo_mem_nhds hmv hvn))
  have h3 : ∀ s ∈ Icc (v₀ - d / 2) (v₀ + d / 2), A.run s ∈ (fun z => pt z) '' ball ((-1 : ℝ) : ℂ) ρ ∧ s ∈ Ioo m n := fun s hs => h2 s (by
    rw [Real.ball_eq_Ioo]; constructor <;> linarith [hs.1, hs.2])
  have h4 : Icc (v₀ - d / 2) (v₀ + d / 2) ⊆ Icc m n := fun s hs => Ioo_subset_Icc_self (h3 s hs).2
  refine ⟨d / 2, E.simple, E.chord.1, E.chord.2.2, by simp [Side.sign], E.hit, hρ, E.at_v, diff, inj, cj, up, mono, at_, lift, flat, fld, val, half_pos hd,
    fun s hs => ⟨c.hm.trans_lt (h3 s hs).2.1, (h3 s hs).2.2.trans_le c.hn⟩, c.cont.mono h4, c.mono.mono h4, fun s hs => c.inside (h3 s hs).2, rfl, fun s hs => ?_⟩
  obtain ⟨z, hz, e⟩ := (h3 s hs).1
  have hz0 : 0 ≤ z.im := N27_4Fin.closure_half_im' (show pt z ∈ closure half by
    rw [show pt z = A.run s from e]; exact E.chord.2.2 ⟨s, ⟨c.hm.trans (h4 hs).1, (h4 hs).2.trans c.hn⟩, rfl⟩)
  exact ⟨z, hz, e.symm, by rw [c.run s (h4 hs), ← hF z hz hz0]; exact congrArg F e.symm⟩

/-- **Until the corner the image is a line piece.** -/
theorem start_line (E : Edge C p x X t t₀ h f a A G l v₀ w r) {m n u₀ u₁ : ℝ} {F : SphereMap} {Z : Curve} {κ : ℝ → ℝ} (c : Cut A m n F Z κ) (hmv : m < v₀) (hvn : v₀ < n)
    (hF : ∀ s ∈ Icc m v₀, ∃ u : ℝ, F (A.run s) = realPt u) (h0 : F (A.run m) = realPt u₀) (h1 : F (A.run v₀) = realPt u₁) : Z.part 0 (κ v₀) = linePiece u₀ u₁ := by
  have hv : v₀ ∈ Ioo m n := ⟨hmv, hvn⟩
  have k := c.inside hv
  refine line_part c.simple le_rfl k.1 k.2.le (fun s hs => ?_) (by rw [← c.zero, c.run m ⟨le_rfl, c.lt.le⟩, h0]) (by rw [c.run v₀ (Ioo_subset_Icc_self hv), h1])
  have := intermediate_value_Icc hmv.le (c.cont.mono (Icc_subset_Icc le_rfl hvn.le))
  rw [c.zero] at this
  obtain ⟨o, ho, rfl⟩ := this hs
  rw [c.run o ⟨ho.1, ho.2.trans hvn.le⟩]
  exact hF o ho

/-- **A piece of the walk after the corner is a piece of the bank.** -/
theorem push (E : Edge C p x X t t₀ h f a A G l v₀ w r) (hX : X.Simple) {s : ℝ} (hs : s ∈ Ioc v₀ w) : ∃ u ∈ Ioc t 1, X.part t u = (A.part v₀ s).map f := by
  have hv0 := E.hv.1.le
  have hsub : ∀ {q o : ℝ}, 0 ≤ q → q ≤ o → o ≤ 1 → (A.part q o).trace ⊆ closure half := fun hq hqo ho => by
    rw [N15_1.trace_part A hq hqo ho]; rintro _ ⟨s, hs, rfl⟩; exact E.chord.2.2 ⟨s, ⟨hq.trans hs.1, hs.2.trans ho⟩, rfl⟩
  have ht : 0 < t := E.hl.1.trans E.hl.2
  obtain ⟨-, κ, k1, k2, k3, k4, k5⟩ := N72_6Fin.Car.exists_clock E.simple hX hv0 E.hw.1.le E.hw.2.le ht.le E.hr.1 E.hr.2.le (E.cont.mono (hsub hv0 E.hw.1.le E.hw.2.le)) E.after
  have hsI : s ∈ Icc v₀ w := Ioc_subset_Icc_self hs
  have hvI : v₀ ∈ Icc v₀ w := ⟨le_rfl, E.hw.1.le⟩
  have hsub' : Icc v₀ s ⊆ Icc v₀ w := Icc_subset_Icc le_rfl hs.2
  refine ⟨κ s, ⟨lt_of_le_of_ne (k3 ▸ k2 hvI hsI hs.1.le) fun e => ?_, ?_⟩, ?_⟩
  · have h1 := k5 s hsI
    rw [← e, ← k3, k5 v₀ hvI] at h1
    have h2 := E.simple ⟨hv0, E.hv.2.le⟩ ⟨hv0.trans hs.1.le, hs.2.trans E.hw.2.le⟩ (E.inj (E.chord.2.2 ⟨v₀, ⟨hv0, E.hv.2.le⟩, rfl⟩)
      (E.chord.2.2 ⟨s, ⟨hv0.trans hs.1.le, hs.2.trans E.hw.2.le⟩, rfl⟩) h1)
    exact hs.1.ne h2
  · exact (k4 ▸ k2 hsI ⟨E.hw.1.le, le_rfl⟩ hs.2 : κ s ≤ r).trans E.hr.2.le
  · rw [N60_4Fin.part_map hv0 hs.1.le (hs.2.trans E.hw.2.le) (E.cont.mono E.chord.2.2)]
    have h1 := N47_2Fin.part_of (d := X) (G := fun o => f (A.run o)) hs.1.le (k1.mono hsub') (k2.mono hsub') fun o ho => k5 o (hsub' ho)
    rwa [k3] at h1

end Edge

end IGBlueprint.Lib.N72_8Fin
