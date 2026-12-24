import IGBlueprint.Lib.N11_4TrimChoiceConn
import IGBlueprint.Lib.N11_4TrimChoiceArc
import IGBlueprint.Lib.N11_4TrimWord
import IGBlueprint.Lib.N11_4PathJan

/-! # Node 11.4: pushing a way off the real line, and the closed set beyond a depth

`joinedIn_push`: a way in the closed half plane which misses a closed set `A` gives a way in the open half plane
which misses `A`.  `zone e d`: what of the closed half plane is not in `near d`; it is closed, connected, and has
points outside the half plane. -/

set_option autoImplicit false
open Set Filter Topology Metric
open scoped unitInterval Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Path

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2

theorem isClosed_upper : IsClosed upper := by
  have e : upper = ((↑) '' {z : ℂ | z.im < 0} : Set Sph)ᶜ := by
    ext p
    induction p using OnePoint.rec with
    | infty =>
      refine ⟨fun _ h => ?_, fun _ => Or.inr rfl⟩
      obtain ⟨z, -, h⟩ := h
      exact OnePoint.coe_ne_infty z h
    | coe z =>
      constructor
      · rintro (⟨w, hw, e⟩ | e) ⟨v, hv, f⟩
        · obtain rfl := OnePoint.coe_injective e
          obtain rfl := OnePoint.coe_injective f
          exact absurd (show v.im < 0 from hv) (not_lt.2 hw)
        · exact absurd e (OnePoint.coe_ne_infty z)
      · intro h
        exact Or.inl ⟨z, show 0 ≤ z.im from not_lt.1 fun k => h ⟨z, k, rfl⟩, rfl⟩
  rw [e]
  exact (OnePoint.isOpen_image_coe.2 (isOpen_lt Complex.continuous_im continuous_const)).isClosed_compl

theorem half_subset_upper : half ⊆ upper := by
  rintro p ⟨z, hz, rfl⟩
  exact Or.inl ⟨z, le_of_lt (α := ℝ) hz, rfl⟩

theorem closure_half_subset_upper : closure half ⊆ upper :=
  closure_minimal half_subset_upper isClosed_upper

theorem isOpen_half : IsOpen (half : Set Sph) :=
  OnePoint.isOpen_image_coe.2 (isOpen_lt continuous_const Complex.continuous_im)

/-- **A way along the boundary can be moved into the half plane.** -/
theorem joinedIn_push {A : Set Sph} (hA : IsClosed A) {p q : Sph} (hp : p ∈ half) (hq : q ∈ half)
    (h : JoinedIn (closure half \ (A ∪ {pole})) p q) : JoinedIn (halfᶜ ∪ A)ᶜ p q := by
  obtain ⟨γ, hγ⟩ := h
  have up : ∀ s : I, ∃ w : ℂ, 0 ≤ w.im ∧ pt w = γ s := by
    intro s
    rcases closure_half_subset_upper (hγ s).1 with ⟨w, hw, e⟩ | e
    · exact ⟨w, hw, e⟩
    · exact absurd (Or.inr e) (hγ s).2
  choose w wim we using up
  have wc : Continuous w := by
    have h1 : Continuous fun s => ((w s : ℂ) : Sph) := by
      have : (fun s => ((w s : ℂ) : Sph)) = γ := funext we
      rw [this]
      exact γ.continuous
    exact (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuous_iff.2 h1
  set K := range w with hK
  have Kc : IsCompact K := isCompact_range wc
  have oA : IsOpen (pt ⁻¹' A)ᶜ := (hA.preimage OnePoint.continuous_coe).isOpen_compl
  have sub : K ⊆ (pt ⁻¹' A)ᶜ := by
    rintro z ⟨s, rfl⟩ k
    have k' : pt (w s) ∈ A := k
    rw [we s] at k'
    exact (hγ s).2 (Or.inl k')
  obtain ⟨δ, δ0, hδ⟩ := Kc.exists_thickening_subset_open oA sub
  set S : Set ℂ := thickening δ K ∩ {z | 0 < z.im} with hS
  have out : ∀ z ∈ S, pt z ∈ (halfᶜ ∪ A)ᶜ := by
    rintro z ⟨hz, him⟩ (k | k)
    · exact k (pt_mem_half.2 him)
    · exact hδ hz k
  have near : ∀ (s : I) (t : ℝ), 0 ≤ t → t ≤ δ / 2 → w s + (t : ℂ) * Complex.I ∈ thickening δ K := by
    intro s t t0 t1
    refine mem_thickening_iff.2 ⟨w s, ⟨s, rfl⟩, ?_⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg t0]
    linarith
  have im : ∀ (z : ℂ) (t : ℝ), (z + (t : ℂ) * Complex.I).im = z.im + t := by
    intro z t
    simp
  have w0 : pt (w 0) = p := (we 0).trans γ.source
  have w1 : pt (w 1) = q := (we 1).trans γ.target
  have i0 : 0 < (w 0).im := pt_mem_half.1 (w0.symm ▸ hp)
  have i1 : 0 < (w 1).im := pt_mem_half.1 (w1.symm ▸ hq)
  have vert : ∀ s : I, 0 < (w s).im →
      JoinedIn (halfᶜ ∪ A)ᶜ (pt (w s)) (pt (w s + ((δ / 2 : ℝ) : ℂ) * Complex.I)) := by
    intro s hs
    refine JoinedIn.ofLine (f := fun t : ℝ => pt (w s + ((t * (δ / 2) : ℝ) : ℂ) * Complex.I))
      (OnePoint.continuous_coe.comp (by fun_prop)).continuousOn (by simp) (by simp) ?_
    rintro _ ⟨t, ht, rfl⟩
    have t0 : 0 ≤ t * (δ / 2) := mul_nonneg ht.1 (by linarith)
    have t1 : t * (δ / 2) ≤ δ / 2 := mul_le_of_le_one_left (by linarith) ht.2
    refine out _ ⟨near s _ t0 t1, ?_⟩
    show 0 < (w s + ((t * (δ / 2) : ℝ) : ℂ) * Complex.I).im
    rw [im]
    linarith
  have along : JoinedIn (halfᶜ ∪ A)ᶜ (pt (w 0 + ((δ / 2 : ℝ) : ℂ) * Complex.I))
      (pt (w 1 + ((δ / 2 : ℝ) : ℂ) * Complex.I)) := by
    refine ⟨⟨⟨fun s => pt (w s + ((δ / 2 : ℝ) : ℂ) * Complex.I),
      OnePoint.continuous_coe.comp (wc.add continuous_const)⟩, rfl, rfl⟩, fun s => ?_⟩
    refine out _ ⟨near s _ (by linarith) le_rfl, ?_⟩
    show 0 < (w s + ((δ / 2 : ℝ) : ℂ) * Complex.I).im
    rw [im]
    have := wim s
    linarith
  have first := vert 0 i0
  have last := vert 1 i1
  rw [w0] at first
  rw [w1] at last
  exact first.trans (along.trans last.symm)

/-! ### The turn and the half plane -/

theorem turn_mem_half (e : End) {p : Sph} (h : p ∈ half) : e.turn p ∈ half := by
  unfold End.turn
  split
  · exact h
  · exact N17_2Raw.mapsTo_exchange_half h

theorem turn_mem_half_iff (e : End) (p : Sph) : e.turn p ∈ half ↔ p ∈ half :=
  ⟨fun h => turn_turn_end e p ▸ turn_mem_half e h, turn_mem_half e⟩

theorem turn_mem_upper (e : End) {p : Sph} (h : p ∈ upper) : e.turn p ∈ upper := by
  unfold End.turn
  split
  · exact h
  · rcases h with ⟨z, hz, rfl⟩ | h
    · by_cases z0 : z = 0
      · subst z0
        exact Or.inr (N35_3.exchange_zero)
      · refine Or.inl ⟨-z⁻¹, ?_, (N35_3.exchange_pt z0).symm⟩
        have hz' : (0 : ℝ) ≤ z.im := hz
        show (0 : ℝ) ≤ (-z⁻¹).im
        rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
        exact div_nonneg hz' (Complex.normSq_nonneg _)
    · rw [mem_singleton_iff.1 h, N35_3.exchange_pole]
      exact Or.inl ⟨0, le_refl (0 : ℝ), rfl⟩

theorem near_eq_turn (e : End) (d : ℝ) : e.near d = e.turn ⁻¹' (End.bottom).near d := by
  have t : ∀ p, (End.bottom).turn p = p := fun p => by
    unfold End.turn
    rw [if_pos rfl]
    rfl
  ext p
  show low (-d) (e.turn p) ↔ low (-d) ((End.bottom).turn (e.turn p))
  rw [t]

/-! ### The zone beyond a depth -/

/-- What of the closed half plane is not within `near d` of the end `e`. -/
def zone (e : End) (d : ℝ) : Set Sph := (e.near d)ᶜ ∩ upper

theorem isClosed_zone (e : End) (d : ℝ) : IsClosed (zone e d) :=
  (N11_4F.isOpen_endNear e d).isClosed_compl.inter isClosed_upper

theorem zone_eq_turn (e : End) (d : ℝ) : zone e d = e.turn '' zone .bottom d := by
  ext p
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨e.turn p, ⟨?_, turn_mem_upper e h2⟩, turn_turn_end e p⟩
    rw [near_eq_turn] at h1
    exact h1
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, turn_mem_upper e h2⟩
    rw [near_eq_turn]
    show e.turn (e.turn q) ∉ (End.bottom).near d
    rw [turn_turn_end]
    exact h1

theorem pole_mem_zone_bottom (d : ℝ) : pole ∈ zone .bottom d := by
  refine ⟨fun h => ?_, Or.inr rfl⟩
  have := (N11_4.Choice.near_pole _ _).1 h
  exact End.noConfusion this

theorem pt_mem_zone_bottom (d : ℝ) (z : ℂ) : pt z ∈ zone .bottom d ↔ 0 ≤ z.im ∧ Real.exp (-d) ≤ ‖z‖ := by
  have u : pt z ∈ upper ↔ 0 ≤ z.im := by
    constructor
    · rintro (⟨w, hw, e⟩ | e)
      · exact OnePoint.coe_injective e ▸ hw
      · exact absurd e (OnePoint.coe_ne_infty z)
    · exact fun h => Or.inl ⟨z, h, rfl⟩
  have n : pt z ∈ (End.bottom).near d ↔ ‖z‖ < Real.exp (-d) := by
    by_cases z0 : z = 0
    · subst z0
      rw [norm_zero]
      exact ⟨fun _ => Real.exp_pos _, fun _ => (N11_4.Choice.near_zero _ _).2 rfl⟩
    · change ((z : Sph)) ∈ (End.bottom).near d ↔ _
      rw [N11_4.Choice.near_coe .bottom d z0]
      have pos : 0 < ‖z‖ := norm_pos_iff.2 z0
      rw [← Real.log_lt_iff_lt_exp pos]
      show d < (-1) * Real.log ‖z‖ ↔ Real.log ‖z‖ < -d
      constructor <;> intro k <;> linarith
  show pt z ∉ (End.bottom).near d ∧ pt z ∈ upper ↔ _
  rw [u, n, not_lt, and_comm]

theorem isPreconnected_zone (e : End) (d : ℝ) : IsPreconnected (zone e d) := by
  rw [zone_eq_turn]
  refine IsPreconnected.image ?_ _ (continuous_turn e).continuousOn
  set f : ℝ × ℝ → Sph := fun x => pt ((x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * Complex.I)) with hf
  have fc : Continuous f := OnePoint.continuous_coe.comp (by fun_prop)
  set S := f '' (Ici (Real.exp (-d)) ×ˢ Icc (0 : ℝ) π) with hS
  have Sc : IsPreconnected S := (isPreconnected_Ici.prod isPreconnected_Icc).image _ fc.continuousOn
  have sub : S ⊆ zone .bottom d := by
    rintro _ ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
    have r0 : 0 < r := (Real.exp_pos _).trans_le hr
    refine (pt_mem_zone_bottom d _).2 ⟨?_, ?_⟩
    · show 0 ≤ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im
      rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      exact mul_nonneg r0.le (Real.sin_nonneg_of_mem_Icc hθ)
    · show Real.exp (-d) ≤ ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg r0.le]
      exact hr
  have rest : zone .bottom d ⊆ S ∪ {pole} := by
    intro p hp
    induction p using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe z =>
      obtain ⟨h1, h2⟩ := (pt_mem_zone_bottom d z).1 hp
      refine Or.inl ⟨(‖z‖, z.arg), ⟨h2, ⟨Complex.arg_nonneg_iff.2 h1, Complex.arg_le_pi z⟩⟩, ?_⟩
      show pt ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)) = pt z
      rw [Complex.norm_mul_exp_arg_mul_I]
  have cl : pole ∈ closure S := by
    have t : Tendsto (fun r : ℝ => pt (r : ℂ)) atTop (𝓝 pole) := by
      have h1 : Tendsto (fun r : ℝ => (r : ℂ)) atTop (cocompact ℂ) := by
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        simp only [Complex.norm_real, Real.norm_eq_abs]
        exact tendsto_abs_atTop_atTop
      have h2 : Tendsto (fun z : ℂ => (z : Sph)) (cocompact ℂ) (𝓝 (OnePoint.infty : Sph)) := by
        rw [← coclosedCompact_eq_cocompact]
        exact OnePoint.tendsto_coe_infty
      exact h2.comp h1
    refine mem_closure_of_tendsto t ?_
    filter_upwards [eventually_ge_atTop (Real.exp (-d))] with r hr
    refine ⟨(r, 0), ⟨hr, le_refl 0, Real.pi_pos.le⟩, ?_⟩
    show pt ((r : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) = pt (r : ℂ)
    simp
  refine Sc.subset_closure (fun p hp => sub hp) fun p hp => ?_
  rcases rest hp with h | h
  · exact subset_closure h
  · rw [mem_singleton_iff.1 h]
    exact cl

theorem turn_pole_mem_zone (e : End) (d : ℝ) : e.turn pole ∈ zone e d := by
  rw [zone_eq_turn]
  exact ⟨pole, pole_mem_zone_bottom d, rfl⟩

theorem turn_pole_notMem_half' (e : End) : e.turn pole ∉ half :=
  fun h => pole_notMem_half ((turn_mem_half_iff e pole).1 h)

theorem zone_meets (e : End) (d : ℝ) : (zone e d ∩ halfᶜ).Nonempty :=
  ⟨e.turn pole, turn_pole_mem_zone e d, turn_pole_notMem_half' e⟩

end IGBlueprint.Lib.N11_4Path
