import IGBlueprint.Lib.N62_6FinInt
import IGBlueprint.Lib.N62_6FinLnk
import IGBlueprint.Lib.N59_1FinInr

/-!
# Node 62.6: the agreement goes on at an interior point

`ae_inner`: the field `g` is the field `h` in the coordinates `F` on `D`. The curve `X` rides on rays of `g`, the curve `L` on rays of `h`, with one
angle. When the image of `X` runs along `L` up to a point of the image of `D`, it does so a bit longer.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_1Fin (Conf Enum)
open IGBlueprint.Lib.N28_2Fin (Fol Co neg)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)

variable {k θ : ℝ} {b' : Steps} {d' q : ℕ → ℂ} {D V : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ} {e : ℕ → ℕ} {ψ : SphereMap} {X L : Curve} {t u : ℝ}

/-- A change of time on an interval gives an agreement. -/
theorem lk_of_time {γ δ : ℝ → Sph} {σ : ℝ → ℝ} {t₁ : ℝ} (h : t ≤ t₁) (hc : ContinuousOn σ (Icc t t₁)) (hm : MonotoneOn σ (Icc t t₁))
    (hp : ∀ s ∈ Icc t t₁, δ (σ s) = γ s) : Lk γ δ t (σ t) t₁ (σ t₁) := by
  refine ⟨h, hm ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h, (hp t ⟨le_rfl, h⟩).symm, (hp t₁ ⟨h, le_rfl⟩).symm, ?_⟩
  ext p; constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨σ s, ⟨hm ⟨le_rfl, h⟩ hs hs.1, hm hs ⟨h, le_rfl⟩ hs.2⟩, hp s hs⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc h hc hr
    exact ⟨s, hs, (hp s hs).symm⟩

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

/-- The common past, in the coordinates of the chart. -/
theorem co_of_lk (C : Conf D V F G A) (hψ : ∀ z ∈ points D, ψ (pt z) = pt (F z)) (hL : L.Simple) (ht : 0 < t) (hu : u ≤ 1)
    (hXt : X.run t ∈ pt '' points D) (hc : ContinuousOn (ψ ∘ X.run) (Icc 0 t)) (hi : InjOn (ψ ∘ X.run) (Icc 0 t))
    (h : Lk (ψ ∘ X.run) L.run 0 0 t u) : Co (neg fun s => value (X.run s)) (neg fun s => G (value (L.run s))) (-t) (-u) := by
  obtain ⟨σ, h1, h2, -, h4, h5⟩ := h.sigma hc hi (run_c L).continuousOn (InjOn.mono (s₂ := Icc 0 1) (Icc_subset_Icc le_rfl hu) hL)
  have ho : IsOpen (pt '' points D) := OnePoint.isOpenEmbedding_coe.isOpenMap _ D.isOpen
  obtain ⟨ε, hε, hw⟩ := Metric.mem_nhds_iff.1 ((run_c X).continuousAt.preimage_mem_nhds (ho.mem_nhds hXt))
  rw [Real.ball_eq_Ioo] at hw
  set δ := min (ε / 2) t with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) ht
  have a1 : δ ≤ ε / 2 := min_le_left _ _
  have a2 : δ ≤ t := min_le_right _ _
  have hm : MapsTo (fun r : ℝ => -r) (Icc (-t) (-t + δ)) (Icc 0 t) := fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
  refine ⟨-t + δ, by linarith, fun r => -σ (-r), by simp only [neg_neg, h4], ?_, ?_, fun r hr => ?_⟩
  · exact (h1.comp continuousOn_neg hm).neg
  · exact fun x hx y hy hxy => neg_lt_neg (h2 (hm hy) (hm hx) (neg_lt_neg hxy))
  · obtain ⟨z, hz, e1⟩ := hw (show -r ∈ Ioo (t - ε) (t + ε) from ⟨by linarith [hr.2], by linarith [hr.1]⟩)
    have e2 : L.run (σ (-r)) = pt (F z) := by rw [(h5 _ (hm hr)).2, Function.comp_apply, ← e1, hψ z hz]
    show G (value (L.run (- -σ (-r)))) = value (X.run (-r))
    rw [neg_neg, e2, ← e1, value_pt, value_pt]
    exact C.inv.1 hz

/-- The common future, back on the sphere. -/
theorem lk_of_co (C : Conf D V F G A) (hψ : ∀ z ∈ points D, ψ (pt z) = pt (F z)) (ht : t < 1) (hu : u < 1)
    (hXt : X.run t ∈ pt '' points D) (hLu : L.run u = ψ (X.run t)) (h : Co (fun s => value (X.run s)) (fun s => G (value (L.run s))) t u) :
    ∃ t' ∈ Ioo t 1, ∃ u' ∈ Ioo u 1, Lk (ψ ∘ X.run) L.run t u t' u' := by
  obtain ⟨t₁, ht₁, σ, rfl, hσ⟩ := h
  have ho : IsOpen (pt '' points D) := OnePoint.isOpenEmbedding_coe.isOpenMap _ D.isOpen
  have hoV : IsOpen (pt '' points V) := OnePoint.isOpenEmbedding_coe.isOpenMap _ V.isOpen
  have hLV : L.run (σ t) ∈ pt '' points V := by
    obtain ⟨z, hz, e1⟩ := hXt
    rw [hLu, ← e1, hψ z hz]; exact ⟨_, C.bij.mapsTo hz, rfl⟩
  have h1 : ∀ᶠ s in 𝓝 t, X.run s ∈ pt '' points D := (run_c X).continuousAt.preimage_mem_nhds (ho.mem_nhds hXt)
  have h2 : ∀ᶠ s in 𝓝 (σ t), L.run s ∈ pt '' points V := (run_c L).continuousAt.preimage_mem_nhds (hoV.mem_nhds hLV)
  have h3 : Tendsto σ (𝓝[Icc t t₁] t) (𝓝 (σ t)) := hσ.cont t ⟨le_rfl, ht₁.le⟩
  have h4 : ∀ᶠ s in 𝓝[Icc t t₁] t, X.run s ∈ pt '' points D ∧ L.run (σ s) ∈ pt '' points V ∧ σ s < 1 :=
    (h1.filter_mono nhdsWithin_le_nhds).and ((h3.eventually h2).and (h3.eventually (eventually_lt_nhds hu)))
  obtain ⟨ε, hε, hw⟩ := Metric.mem_nhdsWithin_iff.1 h4
  set t' := min (t + ε / 2) (min t₁ ((t + 1) / 2)) with ht'
  have b1 : t' ≤ t + ε / 2 := min_le_left _ _
  have b2 : t' ≤ t₁ := (min_le_right _ _).trans (min_le_left _ _)
  have b3 : t' < 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have b4 : t < t' := lt_min (by linarith) (lt_min ht₁ (by linarith))
  have hs : Icc t t' ⊆ Icc t t₁ := Icc_subset_Icc le_rfl b2
  have hg : ∀ s ∈ Icc t t', X.run s ∈ pt '' points D ∧ L.run (σ s) ∈ pt '' points V ∧ σ s < 1 := fun s hs' =>
    hw ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs'.1, hs'.2], hs hs'⟩
  have hmono := hσ.mono.mono hs
  refine ⟨t', ⟨b4, b3⟩, σ t', ⟨hmono ⟨le_rfl, b4.le⟩ ⟨b4.le, le_rfl⟩ b4, (hg t' ⟨b4.le, le_rfl⟩).2.2⟩,
    lk_of_time b4.le (hσ.cont.mono hs) hmono.monotoneOn fun s hs' => ?_⟩
  obtain ⟨⟨z, hz, e1⟩, ⟨y, hy, e2⟩, -⟩ := hg s hs'
  have e3 := hσ.pos s (hs hs')
  simp only [← e1, ← e2, value_pt] at e3
  rw [Function.comp_apply, ← e1, ← e2, hψ z hz, ← e3]
  exact congrArg pt (C.inv.2 hy).symm

/-- **The agreement goes on at an interior point.** -/
theorem ae_inner (hk : flowing k) (hb' : b'.valid) (hd' : ∀ i, d' i ∈ H) (C : Conf D V F G A) (hD : D ≤ hWin) (hV : V ≤ hWin)
    (he : Enum q (points V) e) :
    ∀ᵐ g ∂b'.law, ∀ h : HField, (∀ O : Window, IsCompact (closure (points O)) → closure (points O) ⊆ points D →
        restrictField O g = pullAdd O F (fun v => -chi k * A v) h) → ∀ (b : Steps) (d : ℕ → ℂ), Rcv k θ b d q h →
      (∀ i, N28_2Fin.Fine (around hWin (d i)) (halfRay k θ b (d i) h)) → ∀ X L : Curve, L.Simple →
      (∀ t ∈ Ioo (0:ℝ) 1, X.run t ∈ half → ∃ i, ∃ τ ∈ Lv k θ b' (d' i) g, Germ (fun s => value (X.run s)) (Xr k θ b' (d' i) g) t τ) →
      (∀ u ∈ Ioo (0:ℝ) 1, L.run u ∈ half → ∃ j τ, Ride (fun s => value (L.run s)) (Xr k θ b (d j) h) (Lv k θ b (d j) h) u τ) →
      ∀ ψ : SphereMap, (∀ z ∈ points D, ψ (pt z) = pt (F z)) → ∀ t ∈ Ioo (0:ℝ) 1, ∀ u ∈ Ioo (0:ℝ) 1, X.run t ∈ pt '' points D →
        ContinuousOn (ψ ∘ X.run) (Icc 0 t) → InjOn (ψ ∘ X.run) (Icc 0 t) → Lk (ψ ∘ X.run) L.run 0 0 t u →
          ∃ t' ∈ Ioo t 1, ∃ u' ∈ Ioo u 1, Lk (ψ ∘ X.run) L.run t u t' u' := by
  have hG : ∀ n, G (q (e n)) ∈ H := fun n => hD (C.gmaps (he.mem n))
  have h2 := ae_all_iff.2 fun i => ae_all_iff.2 fun n => N59_1Fin.half_keep hk hb' θ (hG n) (hd' i)
  filter_upwards [ride_chart (θ := θ) hk hb' C hD hV he, h2] with g g1 g2 h hh b d hR hf X L hLs hX hL ψ hψ t ht u hu hXt hc hi hlk
  have hLu : L.run u = ψ (X.run t) := hlk.top.symm
  obtain ⟨z, hz, e1⟩ := hXt
  have e2 : L.run u = pt (F z) := by rw [hLu, ← e1, hψ z hz]
  have hzV := C.bij.mapsTo hz
  obtain ⟨i, τ, hτ, r1⟩ := hX t ht (by rw [← e1]; exact ⟨z, hD hz, rfl⟩)
  obtain ⟨j, τ₁, hr⟩ := hL u hu (by rw [e2]; exact ⟨_, hV hzV, rfl⟩)
  obtain ⟨n, τ', hτ', r2⟩ := g1 h hh b d hR hf _ j u τ₁ hr (by rw [e2]; exact hzV)
  have hco := co_of_lk C hψ hLs ht.1 hu.2.le ⟨z, hz, e1⟩ hc hi hlk
  have hst : Xr k θ b' (d' i) g τ = Xr k θ b' (G (q (e n))) g τ' := by
    rw [r1.pos, r2.pos, e2, ← e1, value_pt, value_pt]; exact (C.inv.1 hz).symm
  have hk' := g2 i n τ hτ τ' hτ' hst ((r1.co_neg.symm.trans hco).trans r2.co_neg)
  exact lk_of_co C hψ ht.2 hu.2 ⟨z, hz, e1⟩ hLu ((r1.co.trans hk').trans r2.co.symm)

end IGBlueprint.Lib.N62_6Fin
