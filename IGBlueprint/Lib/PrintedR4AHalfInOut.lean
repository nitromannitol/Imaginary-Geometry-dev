import IGBlueprint.Lib.PrintedIV17Holds
import IGBlueprint.Lib.PrintedP4Every
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N28_2FinCo
import IGBlueprint.Lib.N62_6FinLin
import IGBlueprint.Lib.PrintedR4AHalfScales
import IGBlueprint.Lib.PrintedR4AHalfCross

/-!
# Half discs at real points: an inner line does not enter a component behind a boundary line and leave it again

The line from the real point `x` has the angle `θ'`, the inner line has the angle `φ`, and the difference is no
multiple of `2π`. So the two never run together, and at every common point the inner line crosses the other or
stays on one side of it. Going into a component and out again costs two crossings, and there is at most one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.PrintedIV.HalfDisc

open IGBlueprint.Lib.N28_2Fin

variable {a b : Passage} {k s t : ℝ} {O : Set ℂ}

/-! ## The angles -/

/-- If two passages have come along together with matching heights, their offsets differ by a period. -/
theorem offsets_of_sameIn (pa : IsPath a) (pb : IsPath b) (hs : s ∈ a.I) (ht : t ∈ b.I) (h : a.sameIn b s t)
    (hm : a.matchedIn b k s t) : ∃ n : ℤ, b.offset - a.offset = n * period k := by
  obtain ⟨w, hw, σ, hσ, F⟩ := (sameIn_iff pa pb hs ht).1 h
  have hw' : -s < w := hw
  have m0 : -s ∈ Icc (-s) w := ⟨le_rfl, hw'.le⟩
  have hpos : ∀ r ∈ Icc (-s) w, b.pos (-(σ r)) = a.pos (-r) := fun r hr => F.pos r hr
  have h0 : a.pos s = b.pos t := by
    have h1 := hpos _ m0
    rw [hσ, neg_neg, neg_neg] at h1
    exact h1.symm
  obtain ⟨u, -, v, -, hus, hvt, -, hag⟩ := hm
  have hev := hag s ⟨hus.le, le_rfl⟩ t ⟨hvt.le, le_rfl⟩ h0
  obtain ⟨da, hda, -, -, -, la⟩ := pa.arc s hs
  obtain ⟨db, hdb, -, -, -, lb⟩ := pb.arc t ht
  have hI : Icc (-s) w ∈ 𝓝[>] (-s) :=
    mem_of_superset (Ioo_mem_nhdsGT hw') Ioo_subset_Icc_self
  have c1 : Tendsto (fun r : ℝ => -r) (𝓝[>] (-s)) (𝓝 s) :=
    (continuous_neg.tendsto' (-s) s (neg_neg s)).mono_left nhdsWithin_le_nhds
  have c2 : Tendsto (fun r : ℝ => -(σ r)) (𝓝[>] (-s)) (𝓝 t) := by
    have h1 : Tendsto σ (𝓝[Icc (-s) w] (-s)) (𝓝 (σ (-s))) := F.cont (-s) m0
    have h2 := (h1.mono_left (nhdsWithin_le_of_mem hI)).neg
    rwa [hσ, neg_neg] at h2
  have c3 : Tendsto (fun r : ℝ => ((-r, -(σ r)), (s, t))) (𝓝[>] (-s)) (𝓝 ((s, t), (s, t))) :=
    (c1.prodMk_nhds c2).prodMk_nhds tendsto_const_nhds
  have e1 : ∀ᶠ r in 𝓝[>] (-s), max u (s - da) < -r :=
    c1.eventually (lt_mem_nhds (max_lt hus (by linarith)))
  have e2 : ∀ᶠ r in 𝓝[>] (-s), max v (t - db) < -(σ r) :=
    c2.eventually (lt_mem_nhds (max_lt hvt (by linarith)))
  obtain ⟨r, ⟨⟨h1, h2⟩, h3⟩, h5⟩ :=
    ((((c3.eventually hev).and e1).and e2).and (Ioo_mem_nhdsGT hw')).exists
  have hr : r ∈ Icc (-s) w := ⟨h5.1.le, h5.2.le⟩
  have h6 : -r < s := by linarith [h5.1]
  have h7 : -(σ r) < t := by
    have h8 := F.mono m0 hr h5.1
    rw [hσ] at h8
    linarith
  have u1 := (le_max_left u (s - da)).trans_lt h2
  have u2 := (le_max_right u (s - da)).trans_lt h2
  have v1 := (le_max_left v (t - db)).trans_lt h3
  have v2 := (le_max_right v (t - db)).trans_lt h3
  have key : a.offset + chi k * a.arg (-r) s = b.offset + chi k * b.arg (-(σ r)) t :=
    h1 ⟨u1.le, h6.le⟩ ⟨v1.le, h7.le⟩ ⟨hus.le, le_rfl⟩ ⟨hvt.le, le_rfl⟩ h6 h7 (hpos r hr).symm h0
  have a1 : ArgOf (a.arg (-r) s) (a.pos s - a.pos (-r)) :=
    la.2 (-r, s) ⟨⟨u2.le, by linarith⟩, ⟨by linarith, by linarith⟩, h6⟩
  have b1 : ArgOf (b.arg (-(σ r)) t) (b.pos t - b.pos (-(σ r))) :=
    lb.2 (-(σ r), t) ⟨⟨v2.le, by linarith⟩, ⟨by linarith, by linarith⟩, h7⟩
  rw [hpos r hr, ← h0] at b1
  obtain ⟨n, hn⟩ := IGBlueprint.Lib.N27_1Fin.argOf_diff a1 b1
  refine ⟨n, ?_⟩
  have h9 : b.offset - a.offset = chi k * (a.arg (-r) s - b.arg (-(σ r)) t) := by linear_combination -key
  rw [h9, hn]
  unfold fullTurn period
  ring

/-- If the offsets do not differ by a period, then the rule of interaction leaves only crossing and staying on
one side. -/
theorem rubs_of_meets (pa : IsPath a) (pb : IsPath b)
    (hM : ∀ s t, a.pairedAt b s t → a.pos s ∈ O → Domain.Meets k a b s t)
    (hoff : ∀ n : ℤ, b.offset - a.offset ≠ n * period k) : Rubs a b k O := by
  intro s hs t ht he hO
  obtain ⟨m1, m2⟩ := hM s t ⟨pa.arc s hs, pb.arc t ht, he⟩ (he.symm ▸ hO)
  have hn : ¬ a.sameIn b s t := fun h => by
    obtain ⟨n, h1⟩ := offsets_of_sameIn pa pb hs ht h (m1 h).1
    exact hoff n h1
  obtain ⟨⟨e, d, hd⟩, h1, -⟩ := m2 hn
  obtain ⟨-, ⟨j, hj⟩, h2, -, h3⟩ := h1 e d hd
  refine ⟨e, d, hd, ?_⟩
  rcases lt_trichotomy (e.sign * d) 0 with h | h | h
  · exact Or.inl (h2.1 h)
  · have h4 : d = 0 := (mul_eq_zero.1 h).resolve_left (by cases e <;> simp [Side.sign])
    refine absurd ?_ (hoff (-j))
    push_cast
    linear_combination h4 - hj
  · exact Or.inr (h3.1 h).1

/-! ## The wall -/

/-- The part of a boundary line up to a time on the real line is near its points in the half-plane an arc. -/
theorem arcs_wall {c : Curve} {θ x y t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (h0 : c.run 0 = realPt x)
    (h1 : c.run t₀ = realPt y) (hinj : InjOn (boundaryPassage k θ c).pos (Ico 0 1)) :
    Arcs (boundaryPassage k θ c) {w | pt w ∈ c.run '' Icc 0 t₀} H := by
  have hc : Continuous c.run := IGBlueprint.Lib.N17_2Window.continuous_run c
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hreal : ∀ {w : ℂ} {r : ℝ}, w ∈ H → pt w ≠ realPt r := by
    intro w r hw he
    have h2 : w = (r : ℂ) := OnePoint.coe_injective he
    have h3 : 0 < w.im := hw
    rw [h2, Complex.ofReal_im] at h3
    exact lt_irrefl _ h3
  rintro w ⟨s, hs, hsw⟩ hw
  have s0 : 0 < s := lt_of_le_of_ne hs.1 fun e => hreal hw (by rw [← hsw, ← e, h0])
  have s1 : s < t₀ := lt_of_le_of_ne hs.2 fun e => hreal hw (by rw [← hsw, e, h1])
  have hpos : ∀ {r : ℝ} {v : ℂ}, c.run r = pt v → (boundaryPassage k θ c).pos r = v := by
    intro r v h
    show value (c.run r) = v
    rw [h]
    rfl
  have hsI : s ∈ Ico (0 : ℝ) 1 := ⟨s0.le, s1.trans ht₀.2⟩
  refine ⟨s, ⟨s0, s1.trans ht₀.2⟩, hpos hsw, fun N hN => ?_, ?_⟩
  · rw [hpos hsw]
    have hK : IsClosed (c.run '' (Icc 0 t₀ \ interior N)) :=
      ((isCompact_Icc.diff isOpen_interior).image hc).isClosed
    have hnot : pt w ∉ c.run '' (Icc 0 t₀ \ interior N) := by
      rintro ⟨r, ⟨hr, hrN⟩, hrw⟩
      have h2 : r = s := hinj ⟨hr.1, hr.2.trans_lt ht₀.2⟩ hsI ((hpos hrw).trans (hpos hsw).symm)
      exact hrN (h2 ▸ mem_interior_iff_mem_nhds.2 hN)
    filter_upwards [hpt.continuousAt.eventually (hK.isOpen_compl.mem_nhds hnot)] with v hv hvE
    obtain ⟨r, hr, hrv⟩ := hvE
    have hrN : r ∈ interior N := by
      by_contra h
      exact hv ⟨r, ⟨hr, h⟩, hrv⟩
    exact ⟨r, interior_subset hrN, hpos hrv⟩
  · have hne : ∀ᶠ r in 𝓝 s, c.run r ≠ pole :=
      hc.continuousAt.eventually (isOpen_ne.mem_nhds (by rw [hsw]; exact OnePoint.coe_ne_infty w))
    filter_upwards [hne, Ioo_mem_nhds s0 s1] with r hr hrI
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 hr
    have h2 : c.run r = pt v := hv.symm
    show pt ((boundaryPassage k θ c).pos r) ∈ c.run '' Icc 0 t₀
    rw [hpos h2, ← h2]
    exact ⟨r, ⟨hrI.1.le, hrI.2.le⟩, rfl⟩

theorem isClosed_wall (c : Curve) (t₀ : ℝ) : IsClosed {w : ℂ | pt w ∈ c.run '' Icc 0 t₀} :=
  ((isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run c)).isClosed).preimage
    (OnePoint.continuous_coe : Continuous pt)

/-! ## The theorem -/

/-- **Not in and out again.** An inner line of another angle does not go into a component of the half-plane off
the first part of a boundary line, coming from outside its closure, and leave the closure again. -/
theorem no_in_out_run (k c θ' φ : ℝ) (hk : flowing k)
    (hv : c + θ' * chi k ∈ Ioo (-lam k) (lam k - π * chi k)) (hφ : ∀ n : ℤ, φ - θ' ≠ n * (2 * π))
    (x : ℝ) (q : ℂ) (hq : q ∈ points hWin) :
    ∀ᵐ g ∂(flat c).law, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, ((flat c).line k x θ' g).run t = realPt y →
      ∀ w : ℂ,
        let C := connectedComponentIn
          (points hWin \ {w | pt w ∈ ((flat c).line k x θ' g).run '' Icc 0 t}) w
        let L := Passage.ray hWin q (halfRay k φ (flat c) q g) k φ
        ¬ ∃ s₁ ∈ L.I, ∃ s₂ ∈ L.I, ∃ s₃ ∈ L.I, s₁ < s₂ ∧ s₂ < s₃ ∧
          L.pos s₁ ∉ closure C ∧ L.pos s₂ ∈ C ∧ L.pos s₃ ∉ closure C := by
  have hb := flat_valid c
  have hP : IsProbabilityMeasure (flat c).law := IGBlueprint.Lib.N42_1Fin.prob_law hk hb
  have hgff := IGBlueprint.Lib.N27_4Fin.gff_law hb
  have hlaw : HasLawOn (flat c).law id (flat c).law := ⟨aemeasurable_id, Measure.map_id⟩
  have hr := IGBlueprint.Lib.N5_2.ready_of_legal (flat_legal hk hv x)
  obtain ⟨Γ, ζ, hF⟩ := IGBlueprint.Lib.N7_1L.exists_isFlowLine_pos hk.1 hb (x := x) (θ := θ') hgff
  have hX : BoundaryLine k (flat c) x θ' (flat c).law id (fun g => (flat c).line k x θ' g) :=
    ⟨(IGBlueprint.Lib.N27_3Fin.measurable_line hk (flat c) x θ').aemeasurable, Γ, ζ, hF,
      IGBlueprint.Lib.N27_4Fin.line_eq hk.1 hF⟩
  have hγ := IGBlueprint.Lib.P4K4.half_sample (θ := φ) hk hb hlaw hq
  have hA : Domain.IsLine k (flat c) (flat c).law id (.bdry x) θ'
      (fun g => boundaryPassage k θ' ((flat c).line k x θ' g)) := ⟨hr, _, hX, rfl⟩
  have hB : Domain.IsLine k (flat c) (flat c).law id (.inner q) φ
      (fun g => Passage.ray hWin q (halfRay k φ (flat c) q g) k φ) := ⟨_, hγ, rfl⟩
  have hfine := ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1
    (IGBlueprint.Lib.N28_4Fin.good hk) hk.2
    (b := Background.proper hWin (flat c).mean) (p := .flow k 0 0) (IGBlueprint.Lib.N43_1Fin.half_fits hb) hγ
  filter_upwards [Domain.interaction_every_halfPlane (flat c).law k hk (flat c) hb id hgff hlaw
      (.bdry x) (.inner q) θ' φ _ _ hA hB,
    Domain.ae_boundary_line_fresh (flat c).law k hk (flat c) hb id hlaw x θ' _ hA,
    mixed_cross_once coverShared_holds (flat c).law k x φ θ' q hk (flat c) hb id hgff hlaw _ hγ _ hX,
    hfine, line_ends hk hv x] with g hM hB1 hone fa h0 t ht y hty w
  obtain ⟨-, pa, hinj, -⟩ := hB1
  have pb : IsPath (Passage.ray hWin q (halfRay k φ (flat c) q g) k φ) := fa.isPath
  have hoff : ∀ n : ℤ, (Passage.ray hWin q (halfRay k φ (flat c) q g) k φ).offset
      - (boundaryPassage k θ' ((flat c).line k x θ' g)).offset ≠ n * period k := by
    intro n hn
    have e1 : (Passage.ray hWin q (halfRay k φ (flat c) q g) k φ).offset = -φ * chi k := by
      show -φ * chi k - ((0 : ℤ) : ℝ) * (Seed.flow k 0 0).r = -φ * chi k
      rw [Int.cast_zero, zero_mul, sub_zero]
    have e2 : (boundaryPassage k θ' ((flat c).line k x θ' g)).offset = -θ' * chi k := rfl
    rw [e1, e2] at hn
    refine hφ (-n) (mul_right_cancel₀ (IGBlueprint.Lib.N27_3K7.chi_pos hk).ne' ?_)
    unfold period at hn
    push_cast
    linear_combination -hn
  exact not_in_out_of QuantumZipper.isOpen_H (isClosed_wall _ t) pb (ray_in_H fa k φ)
    (rubs_of_meets pa pb hM hoff) (arcs_wall ht h0.1 hty hinj) hone.2 w

end IGBlueprint.PrintedIV.HalfDisc
