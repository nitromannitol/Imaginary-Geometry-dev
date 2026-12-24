import IGBlueprint.Lib.N78_MsmCut
import IGBlueprint.Lib.N78_MldArc
import IGBlueprint.Lib.N43_2FinCtc

/-!
# Node 78.1, `success_merged`: `FollowStep`

`contact_clock`: two rays of one angle with a common outgoing arc go on together to the end of the first, with one clock (`N43_2Fin.contactStep` with its clock). `stays`: a
ray which has a common outgoing arc with the boundary line stays on it. `followStep`: so the seed line has merged with the boundary line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Msm
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Moc IGBlueprint.Lib.N78_Mom
open IGBlueprint.Lib.N28_2Fin (Co Fol neg LocArc)
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N78_Mld (ry lv run_time)
open IGBlueprint.Lib.N79_1FedMrg (Turns ae_turns ae_rides)

/-- **Two rays of one angle with a common outgoing arc go on together.** -/
theorem contact_clock {k θ : ℝ} {b : Steps} {z w : ℂ} (hk : flowing k) (hb : b.valid) (hz : z ∈ H) (hw : w ∈ H) :
    ∀ᵐ h ∂b.law, ∀ s ∈ Lv k θ b w h, ∀ t ∈ Lv k θ b z h, Co (Xr k θ b w h) (Xr k θ b z h) s t →
      ∀ s' ∈ Lv k θ b w h, s ≤ s' → ∃ σ : ℝ → ℝ, σ s = t ∧ Fol (Xr k θ b w h) (Xr k θ b z h) s s' σ := by
  obtain ⟨F, hF⟩ : ∃ F, PlaneVersion (sd k) F := (graph28_3 N29_12Fin.frozen27_5 N28_2Proof.n28_2 hk).2.1
  have hpl := plane_contact hk hF θ 0 z w
  simp only [Int.cast_zero, zero_mul, add_zero] at hpl
  have h1 := copy_plane (ι := Bool) hk hF hb (fun i => if i then w else z) (fun _ => θ) (fun i => by cases i <;> simpa) hpl
  filter_upwards [h1, ae_fine_half (θ := θ) hk hb hz, ae_fine_half (θ := θ) hk hb hw] with h h2 h3 h4 s hs t ht hco s' hs' hss
  have hst : Xr k θ b w h s = Xr k θ b z h t := by
    obtain ⟨u, hu, σ, h5, h6⟩ := hco
    rw [← h5]; exact (h6.pos s ⟨le_rfl, le_of_lt hu⟩).symm
  obtain ⟨n₁, hn₁⟩ := before_exit hw h4 hs
  obtain ⟨n₂, hn₂⟩ := before_exit hz h3 ht
  obtain ⟨n₃, hn₃⟩ := before_exit hw h4 hs'
  set N := max n₁ (max n₂ n₃)
  obtain ⟨g, hg, -, h5⟩ := h2 N
  obtain ⟨w1, a1⟩ := hn₁ N (le_max_left _ _)
  obtain ⟨z1, a2⟩ := hn₂ N ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨-, a3⟩ := hn₃ N ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨T, hT, b1, b2, b3⟩ := h5 true w1
  obtain ⟨T', hT', c1, c2, c3⟩ := h5 false z1
  simp only [ite_true] at hT b1 b2 b3
  simp only [Bool.false_eq_true, ite_false] at hT' c1 c2 c3
  have d1 := a1 T b2
  have d2 := a2 T' c2
  have d3 := a3 T b2
  rcases hg s t (by rw [← b3 s d1.le, ← c3 t d2.le]; exact hst) with h6 | ⟨e, he⟩
  · exact absurd hco (h6.of_eq ((gt_mem_nhds d1).mono fun r hr => b3 r (le_of_lt hr)) ((gt_mem_nhds d2).mono fun r hr => c3 r (le_of_lt hr))).1
  · have hlt : ∀ r : Ici s, (r : ℝ) ≤ s' → (e r : ℝ) < T' := fun r hr => by
      by_contra hcon
      have h7 : t ≤ T' := d2.le
      have h8 : e.symm ⟨T', h7⟩ ≤ r := by
        rw [← e.symm_apply_apply r]
        exact e.symm.monotone (not_lt.1 hcon)
      have h9 : ((e.symm ⟨T', h7⟩ : Ici s) : ℝ) ≤ s' := le_trans h8 hr
      refine c2 ?_
      rw [c3 T' le_rfl]
      have h10 := he (e.symm ⟨T', h7⟩)
      rw [e.apply_symm_apply] at h10
      change ln F θ z g T' = _ at h10
      rw [h10, ← b3 _ (h9.trans d3.le)]
      exact b1 _ (h9.trans_lt d3)
    have hmx : ∀ r : ℝ, max s r ∈ Ici s := fun r => le_max_left s r
    refine ⟨fun r => e ⟨max s r, hmx r⟩, ?_, ?_, ?_, ?_⟩
    · have h7 : (⟨max s s, hmx s⟩ : Ici s) = ⊥ := Subtype.ext (max_self s)
      show ((e _ : Ici t) : ℝ) = t
      rw [h7, e.map_bot]; rfl
    · exact (continuous_subtype_val.comp (e.continuous.comp ((continuous_const.max continuous_id).subtype_mk _))).continuousOn
    · intro x hx y hy hxy
      refine e.strictMono (show (⟨max s x, hmx x⟩ : Ici s) < ⟨max s y, hmx y⟩ from ?_)
      show max s x < max s y
      rwa [max_eq_right hx.1, max_eq_right hy.1]
    · intro r hr
      have h7 : (⟨max s r, hmx r⟩ : Ici s) = ⟨r, hr.1⟩ := Subtype.ext (max_eq_right hr.1)
      show Xr k θ b z h ((e ⟨max s r, hmx r⟩ : Ici t) : ℝ) = _
      rw [h7, c3 _ (hlt ⟨r, hr.1⟩ hr.2).le, b3 _ (hr.2.trans d3.le)]
      exact he ⟨r, hr.1⟩

/-- Two clocks on an injective arc are equal. -/
theorem clock_unique {c : ℝ → ℂ} {p q a b : ℝ} {α β : ℝ → ℝ} (hc : InjOn c (Ioo p q)) (hα : ContinuousOn α (Icc a b)) (hβ : ContinuousOn β (Icc a b))
    (h0 : α a = β a) (hm : ∀ r ∈ Icc a b, β r ∈ Ioo p q) (he : ∀ r ∈ Icc a b, c (α r) = c (β r)) : ∀ r ∈ Icc a b, α r = β r := by
  have hcl : IsClosed ({r | α r = β r} ∩ Icc a b) := by
    have h1 : {r | α r = β r} ∩ Icc a b = Icc a b ∩ (fun r => α r - β r) ⁻¹' {0} := by
      ext r; constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, sub_eq_zero.2 h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨sub_eq_zero.1 h2, h1⟩
    rw [h1]; exact (hα.sub hβ).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  refine fun r hr => hcl.Icc_subset_of_forall_exists_gt h0 ?_ hr
  rintro x ⟨hx, hx1⟩ y hy
  have hxI : x ∈ Icc a b := Ico_subset_Icc_self hx1
  have h2 : ∀ᶠ r in 𝓝[Icc a b] x, α r ∈ Ioo p q := (hα x hxI).eventually (Ioo_mem_nhds (by rw [show α x = β x from hx]; exact (hm x hxI).1)
    (by rw [show α x = β x from hx]; exact (hm x hxI).2))
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h2)
  have hy : x < y := hy
  set r := min y (min b (x + δ / 2)) with hr
  have r1 : x < r := lt_min hy (lt_min hx1.2 (by linarith))
  have r2 : r ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have r3 : r ≤ x + δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have rI : r ∈ Icc a b := ⟨hx1.1.trans r1.le, r2⟩
  refine ⟨r, hc (h3 (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith) rI) (hm r rI) (he r rI), r1, min_le_left _ _⟩

/-- What is used of the boundary line `X` and the ray from `z`. -/
structure Go (q : ℝ) (w : Word) (z : ℂ) (d : ℕ → ℂ) (h : HField) : Prop where
  simple : (graphPath q w h).Simple
  start : ∃ y : ℝ, (graphPath q w h).run 0 = realPt y
  last : (graphPath q w h).run 1 = pole
  finite : ∀ t ∈ Ico (0:ℝ) 1, (graphPath q w h).run t ≠ pole
  fine : N28_2Fin.Fine (around hWin z) (halfRay q 0 (N7_1H.stepsOf q w) z h)
  ride : ∀ t ∈ Ioo (0:ℝ) 1, (graphPath q w h).run t ∈ half → ∃ j τ, N62_6Fin.Ride (fun s => value ((graphPath q w h).run s))
    (ry q w (d j) h) (lv q w (d j) h) t τ
  norev : ∀ j, ∀ s ∈ lv q w z h, ∀ t ∈ lv q w (d j) h, ¬ Co (ry q w z h) (neg (ry q w (d j) h)) s (-t)
  clock : ∀ j, ∀ s ∈ lv q w z h, ∀ t ∈ lv q w (d j) h, Co (ry q w z h) (ry q w (d j) h) s t →
      ∀ s' ∈ lv q w z h, s ≤ s' → ∃ σ : ℝ → ℝ, σ s = t ∧ Fol (ry q w z h) (ry q w (d j) h) s s' σ

variable {q : ℝ} {w : Word} {z : ℂ} {d : ℕ → ℂ} {h : HField}

/-- **A little further.** -/
theorem Go.further (G : Go q w z d h) {s r₀ : ℝ} (hs : s ∈ lv q w z h) (hr : r₀ ∈ lv q w z h) (hsr : s < r₀)
    (hT : ∀ r ∈ Icc s r₀, pt (ry q w z h r) ∈ (graphPath q w h).trace) : ∃ δ > 0, ∀ r ∈ Icc r₀ (r₀ + δ), pt (ry q w z h r) ∈ (graphPath q w h).trace := by
  set X := graphPath q w h
  have hP := path_of_fine G.fine
  have hI : Icc s r₀ ⊆ lv q w z h := hP.oc.out hs hr
  have hhalf : ∀ r ∈ lv q w z h, pt (ry q w z h r) ∈ half := fun r hr => ⟨_, hP.maps hr, rfl⟩
  have hval : ∀ {a : ℝ}, a ∈ Ico (0:ℝ) 1 → pt (value (X.run a)) = X.run a := fun ha => N79_1Cross.pt_value (G.finite _ ha)
  obtain ⟨ψ, p1, p2, p3, -⟩ := run_time (X := X) (p := ry q w z h) G.simple (A := Icc s r₀) ordConnected_Icc
    (fun r hr => locArc_of_fine G.fine r (hI hr)) hT
    (fun r hr h1 => by
      obtain ⟨y, hy⟩ := G.start
      obtain ⟨v, hv, h2⟩ := hhalf r (hI hr)
      rw [h1, hy] at h2
      have h3 : 0 < v.im := hv
      rw [OnePoint.coe_injective h2, Complex.ofReal_im] at h3
      exact lt_irrefl _ h3)
    (fun r hr h1 => OnePoint.coe_ne_infty _ (h1.trans G.last))
    (fun r hr τ hτ h1 => by
      obtain ⟨j, τ', h2⟩ := G.ride τ hτ (h1 ▸ hhalf r (hI hr))
      exact ⟨_, τ', h2.germ, G.norev j r (hI hr) τ' h2.mem⟩)
  have m0 : r₀ ∈ Icc s r₀ := ⟨hsr.le, le_rfl⟩
  obtain ⟨ht, htx⟩ := p3 r₀ m0
  set t := ψ r₀ with htd
  obtain ⟨j, ρ, ε, hε, σ, hσ, hF, hL⟩ := G.ride t ht (htx ▸ hhalf r₀ hr)
  set δ := min ε (min (t / 2) ((1 - t) / 2)) with hδ
  have δ0 : 0 < δ := lt_min hε (lt_min (by linarith [ht.1]) (by linarith [ht.2]))
  have δ1 : δ ≤ ε := min_le_left _ _
  have δ2 : δ ≤ t / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have δ3 : δ ≤ (1 - t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have i1 : Icc (t - δ) (t + δ) ⊆ Icc (t - ε) (t + ε) := Icc_subset_Icc (by linarith) (by linarith)
  have i2 : Icc (t - δ) (t + δ) ⊆ Ico 0 1 := fun r hr => ⟨by linarith [hr.1, ht.1], by linarith [hr.2, ht.2]⟩
  have hF' := (hF.cont.mono i1)
  have hM' := (hF.mono.mono i1)
  have e1 : t - δ ∈ Icc (t - δ) (t + δ) := ⟨le_rfl, by linarith⟩
  have e2 : t + δ ∈ Icc (t - δ) (t + δ) := ⟨by linarith, le_rfl⟩
  have e3 : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hsurj : ∀ x ∈ Ioo (σ (t - δ)) (σ (t + δ)), ∃ a ∈ Icc (t - δ) (t + δ), σ a = x := fun x hx =>
    intermediate_value_Icc (by linarith) hF' (Ioo_subset_Icc_self hx)
  have hinj : InjOn (ry q w (d j) h) (Ioo (σ (t - δ)) (σ (t + δ))) := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := hsurj x hx
    obtain ⟨b, hb, rfl⟩ := hsurj y hy
    rw [hF.pos a (i1 ha), hF.pos b (i1 hb)] at hxy
    have h1 : X.run a = X.run b := by rw [← hval (i2 ha), ← hval (i2 hb)]; exact congrArg pt hxy
    rw [G.simple ⟨(i2 ha).1, (i2 ha).2.le⟩ ⟨(i2 hb).1, (i2 hb).2.le⟩ h1]
  -- a time before
  obtain ⟨s'', hs'', hs1⟩ : ∃ s'' ∈ Ico s r₀, t - δ < ψ s'' := by
    have h1 := (p1 r₀ m0).eventually (lt_mem_nhds (show t - δ < ψ r₀ by rw [← htd]; linarith))
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h1)
    refine ⟨max s (r₀ - η / 2), ⟨le_max_left _ _, max_lt hsr (by linarith)⟩, h2 ?_ ⟨le_max_left _ _, max_le hsr.le (by linarith)⟩⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (max_le hsr.le (by linarith)))]
    linarith [le_max_right s (r₀ - η / 2)]
  have j1 : Icc s'' r₀ ⊆ Icc s r₀ := Icc_subset_Icc_left hs''.1
  have hψ : ∀ r ∈ Icc s'' r₀, ψ r ∈ Ioo (t - δ) (t + δ) := fun r hr => by
    have h1 := p2.monotoneOn (j1 ⟨le_rfl, hs''.2.le⟩) (j1 hr) hr.1
    have h2 := p2.monotoneOn (j1 hr) m0 hr.2
    exact ⟨by linarith, by rw [← htd] at h2; linarith⟩
  have hψ' : ∀ r ∈ Icc s'' r₀, ψ r ∈ Icc (t - δ) (t + δ) := fun r hr => Ioo_subset_Icc_self (hψ r hr)
  have hfol : Fol (ry q w z h) (ry q w (d j) h) s'' r₀ (σ ∘ ψ) := by
    refine ⟨hF'.comp (p1.mono j1) hψ', fun a ha b hb hab => hM' (hψ' a ha) (hψ' b hb) (p2 (j1 ha) (j1 hb) hab), fun r hr => ?_⟩
    show ry q w (d j) h (σ (ψ r)) = _
    rw [hF.pos _ (i1 (hψ' r hr))]
    show value (X.run (ψ r)) = _
    rw [(p3 r (j1 hr)).2, N79_1Cross.value_pt]
  have hs2 : s'' ∈ Icc s'' r₀ := ⟨le_rfl, hs''.2.le⟩
  obtain ⟨η, hη, h1⟩ := Metric.isOpen_iff.1 hP.op r₀ hr
  have hr1 : r₀ + η / 2 ∈ lv q w z h := h1 (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  obtain ⟨τ, t1, t2⟩ := G.clock j s'' (hI (j1 hs2)) (σ (ψ s'')) (hL _ (i1 (hψ' s'' hs2))).1 ⟨r₀, hs''.2, σ ∘ ψ, rfl, hfol⟩ _ hr1 (by linarith [hs''.2])
  have k1 : Icc s'' r₀ ⊆ Icc s'' (r₀ + η / 2) := Icc_subset_Icc_right (by linarith)
  have hτ : τ r₀ = σ t := clock_unique (c := ry q w (d j) h) (β := σ ∘ ψ) hinj (t2.cont.mono k1) hfol.cont t1
    (fun r hr => ⟨hM' e1 (hψ' r hr) (hψ r hr).1, hM' (hψ' r hr) e2 (hψ r hr).2⟩) (fun r hr => by rw [t2.pos r (k1 hr), hfol.pos r hr]) r₀ ⟨hs''.2.le, le_rfl⟩
  have m1 : r₀ ∈ Icc s'' (r₀ + η / 2) := ⟨hs''.2.le, by linarith⟩
  have h2 := (t2.cont r₀ m1).eventually (Ioo_mem_nhds (show σ (t - δ) < τ r₀ by rw [hτ]; exact hM' e1 e3 (by linarith)) (show τ r₀ < σ (t + δ) by rw [hτ]; exact hM' e3 e2 (by linarith)))
  obtain ⟨η', hη', h3⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h2)
  refine ⟨min (η / 2) (η' / 2), lt_min (by linarith) (by linarith), fun r hr => ?_⟩
  have u1 : r ≤ r₀ + η / 2 := hr.2.trans (by linarith [min_le_left (η / 2) (η' / 2)])
  have u2 : r ≤ r₀ + η' / 2 := hr.2.trans (by linarith [min_le_right (η / 2) (η' / 2)])
  have u3 : r ∈ Icc s'' (r₀ + η / 2) := ⟨hs''.2.le.trans hr.1, u1⟩
  obtain ⟨a, ha, h4⟩ := hsurj _ (h3 (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]; linarith) u3)
  have h5 : ry q w z h r = value (X.run a) := by rw [← t2.pos r u3, ← h4]; exact hF.pos a (i1 ha)
  rw [h5, hval (i2 ha)]
  exact ⟨a, ⟨(i2 ha).1, (i2 ha).2.le⟩, rfl⟩

end IGBlueprint.Lib.N78_Msm
