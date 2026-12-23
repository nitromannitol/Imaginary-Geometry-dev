import IGBlueprint.Lib.N72_8FinGorTwH
import IGBlueprint.Lib.N59_1FinTrkCln

/-!
# Node 72.8: `TwinStep`

`twinStep`: two curves with a common start until the real point `z`, whose walks restart at `z` or at common landings close to `z`, go on together.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib

/-- An earlier piece of a simple curve is away from a later point, also in a map. -/
theorem off_near {X : Curve} (hX : X.Simple) {m t : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (hmt : m < t) (ht : t ≤ 1) {h : ℂ → ℂ} {y : ℂ} (hc : ContinuousAt h y)
    (e : X.run t = pt (h y)) : ∀ᶠ w in 𝓝 y, pt (h w) ∉ X.run '' Icc 0 m := by
  have h1 : IsClosed (X.run '' Icc 0 m) := (isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed
  have h2 : pt (h y) ∉ X.run '' Icc 0 m := by
    rintro ⟨s, hs, h3⟩
    have := hX ⟨hs.1, hs.2.trans hm.2.le⟩ ⟨hm.1.le.trans hmt.le, ht⟩ (h3.trans e.symm)
    linarith [hs.2]
  exact (OnePoint.continuous_coe.continuousAt.comp hc).eventually (h1.isOpen_compl.mem_nhds h2)

/-- The marks near a point. -/
theorem fin_near (S : Finset ℝ) (y : ℝ) : ∀ᶠ w : ℝ in 𝓝 y, w ∈ S → w = y := by
  have h1 : ((S : Set ℝ) \ {y})ᶜ ∈ 𝓝 y := ((S.finite_toSet.subset sdiff_subset).isClosed).isOpen_compl.mem_nhds (by simp)
  filter_upwards [h1] with w hw h
  by_contra hn; exact hw ⟨h, hn⟩

/-- **`TwinStep`.** -/
theorem twinStep : TwinStep := by
  intro k hk C GG S E hC θ ht W g X Y hX hY t h1 v h2 hm σ z A b G φ a o y ρ ε κ L A' b' G' φ' a' o' y' ρ' ε' κ' L' q hq q' hq' hyp
  obtain ⟨ψ, α, r₀, hr₀, hrρ, at_, val, br⟩ := bridge_of L L'
  have hy : (y : ℂ) ∈ ball (y : ℂ) r₀ := mem_ball_self hr₀
  have B₀ := (br r₀ hr₀ le_rfl).1
  have cψ : ContinuousAt ψ (y : ℂ) := B₀.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hy)
  have cφ : ContinuousAt φ (y : ℂ) := L.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self L.pos))
  have t0 := L.time L.ends.1
  have t1 := L.time L.ends.2
  have t0' := L'.time L'.ends.1
  have t1' := L'.time L'.ends.2
  have ko : κ (o - ε) < t := by rw [← L.mid]; exact L.incr L.ends.1 L.ends.2 (by linarith [L.tpos])
  have ko' : κ' (o' - ε') < v := by rw [← L'.mid]; exact L'.incr L'.ends.1 L'.ends.2 (by linarith [L'.tpos])
  have ez : X.run t = pt (φ y) := by
    have := (L.push L.ends.2 L.real).2
    rwa [L.mid] at this
  have f1 := off_near L.simple t0 (by linarith [L.tpos] : o - ε < o) t1.2.le (h := fun w => w) (y := (y : ℂ)) continuousAt_id L.real
  have f2 := off_near hX (L.maps L.ends.1) ko h1.2.le cφ ez
  have f3 := off_near L'.simple t0' (by linarith [L'.tpos] : o' - ε' < o') t1'.2.le cψ (by rw [at_]; exact L'.real)
  have f4 := off_near hY (L'.maps L'.ends.1) ko' h2.2.le cφ ((N59_1Fin.arc_run hm).2.symm.trans ez)
  have re1 : ContinuousAt (fun w : ℂ => w.re) (y : ℂ) := Complex.continuous_re.continuousAt
  have re2 : ContinuousAt (fun w : ℂ => (ψ w).re) (y : ℂ) := Complex.continuous_re.continuousAt.comp cψ
  have v1 : ((y : ℂ)).re = y := Complex.ofReal_re y
  have v2 : (ψ (y : ℂ)).re = y' := by rw [at_]; exact Complex.ofReal_re y'
  have m1 : ContinuousAt (fun w : ℂ => σ.sign * w.re) (y : ℂ) := continuousAt_const.mul re1
  have m2 : ContinuousAt (fun w : ℂ => σ.sign * (ψ w).re) (y : ℂ) := continuousAt_const.mul re2
  have s1 : ∀ᶠ w : ℂ in 𝓝 (y : ℂ), 0 < σ.sign * w.re := m1.eventually (lt_mem_nhds (by show 0 < σ.sign * (y : ℂ).re; rw [v1]; exact L.side))
  have s2 : ∀ᶠ w : ℂ in 𝓝 (y : ℂ), 0 < σ.sign * (ψ w).re := m2.eventually (lt_mem_nhds (by show 0 < σ.sign * (ψ y).re; rw [v2]; exact L'.side))
  have c1 : ∀ᶠ w : ℂ in 𝓝 (y : ℂ), w.re ∈ b.changes → w.re = y :=
    re1.eventually (p := fun x : ℝ => x ∈ b.changes → x = y) (by show ∀ᶠ x in 𝓝 (y : ℂ).re, _; rw [v1]; exact fin_near b.changes y)
  have c2 : ∀ᶠ w : ℂ in 𝓝 (y : ℂ), (ψ w).re ∈ b'.changes → (ψ w).re = y' :=
    re2.eventually (p := fun x : ℝ => x ∈ b'.changes → x = y') (by show ∀ᶠ x in 𝓝 (ψ y).re, _; rw [v2]; exact fin_near b'.changes y')
  obtain ⟨r₁, hr₁, all⟩ := Metric.eventually_nhds_iff_ball.1 ((f1.and f2).and ((f3.and f4).and ((s1.and s2).and (c1.and c2))))
  have hr : 0 < min r₀ r₁ := lt_min hr₀ hr₁
  obtain ⟨Br, hf⟩ := br _ hr (min_le_left _ _)
  set r := min r₀ r₁
  have i0 : ball (y : ℂ) r ⊆ ball (y : ℂ) r₀ := ball_subset_ball (min_le_left _ _)
  have i1 : ball (y : ℂ) r ⊆ ball (y : ℂ) r₁ := ball_subset_ball (min_le_right _ _)
  -- the times close to `o`
  have e8 : ∀ᶠ s in 𝓝 o, A.run s ∈ (fun w => pt w) '' ball (y : ℂ) r := by
    refine (N17_2Window.continuous_run A).continuousAt.eventually ?_
    rw [L.real]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds (mem_image_of_mem _ (mem_ball_self hr))
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 e8
  obtain ⟨u, hu, e, he, w₁, w₂, hue, hcase, RA, RB⟩ := hyp (max (o - ε) (o - δ)) (max_lt (by linarith [L.tpos]) (by linarith)) (o' - ε') (by linarith [L'.tpos])
  have Q : Close X Y A A' φ φ' ψ α σ κ κ' o o' ε ε' y y' ρ' r t v u e :=
    { bri := Br
      at_ := at_
      val := fun w hw => val w (i0 hw)
      side := fun w hw => by
        have := (all _ (i1 hw)).2.2.1
        rwa [Complex.ofReal_re] at this
      far := fun ζ hζ => ⟨(all ζ (i1 hζ)).1, (all ζ (i1 hζ)).2.1⟩
      hu := ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩
      he := he
      hin := fun s hs => by
        obtain ⟨ζ, hζ, h3⟩ := hb s (by
          rw [mem_ball, Real.dist_eq, abs_lt]
          have := (le_max_right (o - ε) (o - δ)).trans_lt hu.1
          constructor <;> linarith [hs.1, hs.2])
        exact ⟨ζ, hζ, h3.symm⟩
      hm := hm
      hue := hue }
  refine close_go hk.1 hC hX hY h1 h2 L L' Q ((min_le_left _ _).trans hrρ) hf (fun w hw h3 => ?_) hcase hq hq' RA RB
  obtain ⟨g1, g2⟩ := (all _ (i1 hw)).2.2.2
  rw [Complex.ofReal_re] at g1
  rcases h3 with h3 | h3
  · exact g1 h3
  · have h4 := g2 h3
    refine Complex.ofReal_injective (Br.inj hw (mem_ball_self hr) ?_)
    rw [Br.real hw, h4, at_]

end IGBlueprint.Lib.N72_8Fin
