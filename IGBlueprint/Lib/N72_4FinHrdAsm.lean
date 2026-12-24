import IGBlueprint.Lib.N72_4FinPul
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N53_2FinTra
import IGBlueprint.Lib.N19_1CorArc
import IGBlueprint.Lib.N8_2FinJn
import IGBlueprint.Lib.N15_1Gaps
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N55_1FinAsm

/-!
# Node 72.4: `OrdStep` and `ProbeStep` from the steps about gate pairs

`ordStep_of : SeenStep → GateEndStep → OrdStep` and `probeStep_of : GeoStep → SeenStep → GateAeStep → TrapStep → ProbeStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Rec)
open IGBlueprint.Lib.N60_4Fin (join_split join_adj)

theorem points_hb (x r : ℝ) : points (hb x r) = H ∩ Metric.ball (x : ℂ) r :=
  (QuantumZipper.isOpen_H.inter Metric.isOpen_ball).interior_eq

theorem hb_re {x r : ℝ} {z : ℂ} (h : z ∈ points (hb x r)) : |z.re - x| < r := by
  rw [points_hb] at h
  have h1 : ‖z - x‖ < r := by simpa [dist_eq_norm] using h.2
  exact (by simpa using Complex.abs_re_le_norm (z - x) : |z.re - x| ≤ _).trans_lt h1

/-- The projection is injective on a small window. -/
theorem raw_hb {x r : ℝ} (hr : r ≤ 1/2) : InjOn raw (onSphere (hb x r)) := by
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ e
  rw [N72_3Fin.raw_pt, N72_3Fin.raw_pt] at e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective e)
  have h0 : (fullTurn : ℂ) * Complex.I ≠ 0 := by
    unfold fullTurn; simp [Real.pi_ne_zero]
  have h1 : y = z + n := by
    refine mul_left_cancel₀ h0 (hn.trans ?_)
    unfold fullTurn; push_cast; ring
  have h2 := abs_lt.1 (hb_re hy)
  have h3 := abs_lt.1 (hb_re hz)
  have h4 : y.re = z.re + n := by rw [h1]; simp
  have h5 : (n : ℝ) < 1 := by linarith [h2.2, h3.1]
  have h6 : (-1 : ℝ) < n := by linarith [h2.1, h3.2]
  have h7 : n = 0 := by
    have a1 : n < 1 := by exact_mod_cast h5
    have a2 : -1 < n := by exact_mod_cast h6
    omega
  show pt y = pt z
  rw [h1, h7]; simp

theorem hb_H (x r : ℝ) : points (hb x r) ⊆ H := by rw [points_hb]; exact inter_subset_left

theorem wall_half {p : ConeProfile} {u : DiskPair} {d : ConeCollision} (h : Fut p u d) (s : Side) :
    (d.walls s).Simple ∧ (d.walls s).trace ⊆ closure half :=
  ⟨(h.recs.2.2.2.1 s).2.1, (h.recs.2.2.2.1 s).2.2.1.trans h.sub⟩

theorem flow {p : ConeProfile} (h : Fit p) : flowing (dual p.K) := N19_1Cor.dual_flow h.1.1

/-- **`OrdStep` from the steps.** -/
theorem ordStep_of (h1 : SeenStep) (h2 : GateEndStep) : OrdStep := by
  intro p hF w T hT
  obtain ⟨T', hT', h3⟩ := h2 _ (flow hF) T hT
  filter_upwards [h1 p hF w T' hT'] with u h4 d hd s j t hj hg ⟨ht, a, hat, ha, hop, _⟩
  obtain ⟨g, G, r, φ, α, m, n, ρ, τ, hr, hgo, hgh, hG, hM⟩ := h4 d hd s j t hj hg ht (1/2) (by norm_num)
  obtain ⟨⟨a', ha', W, h5⟩, b, hb', h6⟩ := h3 g G _ r _ _ t φ α m n ρ τ hgo hG hM (wall_half hd s).1 (wall_half hd s).2 ⟨a, hat, ha.1, hop⟩
  rw [hgh] at h5 h6
  rw [← hd.W, ← hd.field] at h5 h6
  exact ⟨⟨a', ha', W, pullStep d p T s W _ _ _ (hb_H _ _) (raw_hb hr.le) hF h5⟩, b, hb',
    pullStep d p T s _ _ _ (fun _ _ _ => True) (hb_H _ _) (raw_hb hr.le) hF h6⟩

theorem Rg.mono {k : ℝ} {T T' : TestFamily} (hT : T ⊆ T') {V : Window} {h : Fld V} {W : Word} {B : Curve} {J J' : Cap → SphereMap → Curve → ℝ → Prop}
    (hJ : ∀ N f C v, J N f C v → J' N f C v) (H : Rg k T h W B J) : Rg k T' h W B J' := by
  obtain ⟨U, f, a, N, C, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, v, hv, h10, h11, h12⟩ := H
  exact ⟨U, f, a, N, C, G, h1, hT h2, h3, h4, h5, h6, h7, h8, h9, v, hv, h10, h11, hJ _ _ _ _ h12⟩

theorem Full.inter {k : ℝ} {T T' : TestFamily} (h : Full k T) (h' : Full k T') : Full k (T ∩ T') :=
  ⟨h.1.inter h'.1, fun W hW => by filter_upwards [h.2 W hW, h'.2 W hW] with u a b using ⟨a, b⟩⟩

/-- A point off a curve arc has a disc which misses the arc. -/
theorem miss_ball {K : Set Sph} (hK : IsClosed K) {z : ℂ} (hz : pt z ∉ K) : ∃ ε > 0, Disjoint (pt '' Metric.closedBall z ε) K := by
  have h1 : pt ⁻¹' Kᶜ ∈ 𝓝 z := (hK.isOpen_compl.preimage OnePoint.continuous_coe).mem_nhds hz
  obtain ⟨ε, h2, h3⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  exact ⟨ε, h2, disjoint_left.2 fun _ ⟨y, hy, e⟩ hx => h3 hy (by show pt y ∈ K; rw [e]; exact hx)⟩

/-- The tail of a caught probe. -/
theorem caught {B D₂ : Curve} (hj : B.finish = D₂.start) {S : Set Sph} {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (hS : ((B.join D₂).part 0 v).trace ⊆ S)
    (hn : D₂.start ∉ S) : ∃ E : Curve, E.start = (B.join D₂).run v ∧ E.finish = D₂.start ∧ E.trace ⊆ (B.join D₂).trace ∧ (B.join D₂).part v 1 = E.join D₂ := by
  obtain ⟨θ, hθ, h1, h2⟩ := join_split hj
  have h3 : (B.join D₂).run θ = D₂.start := by
    rw [← N60_4Fin.part_start (B.join D₂) θ 1, h2]
  have h4 : v ≤ θ := by
    by_contra h
    refine hn (hS ?_)
    rw [N15_1.trace_part _ le_rfl hv.1.le hv.2.le, ← h3]
    exact ⟨θ, ⟨hθ.1, (not_le.1 h).le⟩, rfl⟩
  refine ⟨(B.join D₂).part v θ, N60_4Fin.part_start _ _ _, (N60_4Fin.part_finish _ _ _).trans h3, ?_, ?_⟩
  · rw [N15_1.trace_part _ hv.1.le h4 hθ.2]
    exact image_mono (Icc_subset_Icc hv.1.le hθ.2)
  · exact (join_adj (B.join D₂) h4 hθ.2).symm.trans (congrArg _ h2)

theorem probe_key (h1 : SeenStep) (h2 : GateAeStep) (h3 : TrapStep) {p : ConeProfile} (hF : Fit p) (w : ℝ) {T : TestFamily} (hT : Full (dual p.K) T)
    (z : ℕ → ℝ) (s : Side) {j : ℕ} (hj : 1 ≤ j) (hg : 0 < gap p s j) (hh : gap p s j / lam (dual p.K) - 2 ∈ Ioo (-2 : ℝ) 0) :
    ∀ᵐ u ∂one p w, ∀ d, Fut p u d → ∀ t ∈ d.trueVisits s j, t ∈ closure (d.trueVisits s j ∩ Iio t) →
      let h := gap p s j / lam (dual p.K)-2
      ∀ ε > 0, ∃ a b, t-ε < a ∧ a < b ∧ b < t ∧
        a ∈ d.trueVisits s j ∧ b ∈ d.trueVisits s j ∧
        ((d.walls s).part a b).openTrace ⊆ half ∧ d.reading s b < d.reading s a ∧
        (∃ r ∈ Ioo t 1, recordGraph d p T s (.adjacent h 0)
          ((d.walls s).part b r) (fun _ _ _ => True)) ∧
        ∀ i, z i ∈ Ioo (d.reading s b) (d.reading s a) →
          ∃ (B : Curve), ∃ v ∈ Ioo a b, ∃ r ∈ Ioo t 1,
            B.start = realPt (z i) ∧ B.finish = (d.walls s).run v ∧
            B.trace ⊆ closure half ∧
            recordGraph d p T s (.adjacent h (-2-h))
              (B.join ((d.walls s).part v r)) (fun _ _ _ => True) := by
  obtain ⟨T₁, hT₁, h4⟩ := h3 p hF w s _ hh T hT
  obtain ⟨T', hT', h5⟩ := h2 _ (flow hF) _ (hT.inter hT₁)
  have h6 : ∀ᵐ u ∂one p w, ∀ i, (∀ n : ℤ, z i ≠ n) → _ := ae_all_iff.2 fun i => by
    by_cases hi : ∀ n : ℤ, z i ≠ n
    · exact (h4 (z i) hi).mono fun u h _ => h
    · exact ae_of_all _ fun u h => absurd h hi
  filter_upwards [h1 p hF w T' hT', h6] with u h7 h8 d hd t ht hacc h ε hε
  set x := d.reading s t with hx
  obtain ⟨ht0, y, hy, hyt⟩ := ht
  have hxy : x = y := by rw [hx]; show (value ((d.walls s).run t)).re = y; rw [← hyt]; rfl
  have hrun : (d.walls s).run t = realPt x := by rw [hxy]; exact hyt.symm
  rw [← hxy] at hy
  have hfoot := hd.recs.1.2
  obtain ⟨r₁, hr₁, k1, k2, k3⟩ : ∃ r₁ > 0, r₁ ≤ 1/2 ∧ r₁ ≤ x - ((j:ℝ)-1) ∧ r₁ ≤ (j:ℝ) + d.foot - x :=
    ⟨min (1/2) (min (x - ((j:ℝ)-1)) ((j:ℝ) + d.foot - x)), lt_min (by norm_num) (lt_min (by linarith [hy.1]) (by linarith [hy.2])),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨g, G, r, φ, α, m, n, ρ, τ, hr, hgo, hgh, hG, hM⟩ := h7 d hd s j t hj hg ⟨ht0, y, hxy ▸ hy, hyt⟩ (r₁/2) (by linarith)
  have hr0 := hM.pos
  obtain ⟨hS, hA⟩ := wall_half hd s
  have hAe := h5 g G _ r _ _ t φ α m n ρ τ hgo hG hM hS hA
    (closure_mono (inter_subset_inter_left _ fun q hq => by obtain ⟨_, v, _, e⟩ := hq; exact ⟨v, e⟩) hacc)
  rw [hgh] at hAe
  -- the wall near the contact
  have hin : ∀ᶠ q in 𝓝 t, (d.walls s).run q ∈ pt '' Metric.ball (x : ℂ) r :=
    (N60_4Fin.run_cont (d.walls s)).continuousAt.eventually_mem
      (by rw [hrun]; exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨_, Metric.mem_ball_self hr0, rfl⟩)
  obtain ⟨δ, hδ, hin⟩ := Metric.eventually_nhds_iff.1 hin
  obtain ⟨a, b, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hAe (min ε (min δ t)) (lt_min hε (lt_min hδ ht0.1))
  have m1 := min_le_left ε (min δ t)
  have m2 : min ε (min δ t) ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : min ε (min δ t) ≤ t := (min_le_right _ _).trans (min_le_right _ _)
  have hnear : ∀ q, t - min ε (min δ t) < q → q < t → (d.walls s).run q ∈ range realPt →
      (d.walls s).run q = realPt (d.reading s q) ∧ |d.reading s q - x| < r := fun q q1 q2 ⟨v, hv⟩ => by
    obtain ⟨c, hc, e⟩ := hin (y := q) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have e1 : d.reading s q = v := by show (value ((d.walls s).run q)).re = v; rw [← hv]; rfl
    have e2 : c = (v : ℂ) := OnePoint.coe_injective (e.trans hv.symm)
    refine ⟨by rw [e1]; exact hv.symm, ?_⟩
    rw [e1]; rw [e2] at hc
    have e3 : dist (v : ℂ) x < r := hc
    rwa [Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re, Real.dist_eq] at e3
  obtain ⟨b1, b2⟩ := hnear a a1 (a2.trans a3) a4
  obtain ⟨b3, b4⟩ := hnear b (a1.trans a2) a3 a5
  have hvis : ∀ q, 0 < q → q < t → (d.walls s).run q = realPt (d.reading s q) → |d.reading s q - x| < r → q ∈ d.trueVisits s j :=
    fun q q1 q2 q3 q4 => ⟨⟨q1, q2.trans ht0.2⟩, _, ⟨by linarith [(abs_lt.1 q4).1], by linarith [(abs_lt.1 q4).2]⟩, q3.symm⟩
  have hpos : 0 < a := by linarith
  rw [← hd.W, ← hd.field] at a8 a9 
  have hrw : r ≤ 1/2 := by linarith
  have hpull : ∀ (r' : ℝ), r' ≤ 1/2 → ∀ (W : Word) (B : Curve) (J : Cap → SphereMap → Curve → ℝ → Prop) (T₀ : TestFamily), T₀ ⊆ T →
      Rg (dual p.K) T₀ (dfl p (d.restart.W 0) d.field s (hb x r')) W B J → recordGraph d p T s W B fun _ _ _ => True := fun r' hr' W B J T₀ h0 hR =>
    pullStep d p T s W B _ (fun _ _ _ => True) (hb_H _ _) (raw_hb hr') hF (hR.mono h0 fun _ _ _ _ _ => trivial)
  refine ⟨a, b, by linarith, a2, a3, hvis a hpos (a2.trans a3) b1 b2, hvis b (hpos.trans a2) a3 b3 b4, a6, a7, ?_, fun i hi => ?_⟩
  · obtain ⟨r', hr', hR⟩ := a8
    exact ⟨r', hr', hpull r hrw _ _ _ _ inter_subset_left hR⟩
  -- one point of the list
  have hzx : z i ∈ Ioo (x-r) (x+r) := ⟨by linarith [(abs_lt.1 b4).1, hi.1], by linarith [(abs_lt.1 b2).2, hi.2]⟩
  have hint : ∀ n : ℤ, (n:ℝ) ∉ Icc (x - 2*r) (x + 2*r) := fun n hn => by
    have c1 : ((j:ℤ):ℝ) - 1 < n := by push_cast; linarith [hn.1]
    have c2 : (n:ℝ) < ((j:ℤ):ℝ) := by push_cast; linarith [hn.2]
    have c3 : (j:ℤ) - 1 < n := by exact_mod_cast c1
    have c4 : n < (j:ℤ) := by exact_mod_cast c2
    omega
  have hK : IsClosed ((d.walls s).run '' Icc a b) := (isCompact_Icc.image (N60_4Fin.run_cont _)).isClosed
  have hzK : pt ((z i : ℝ) : ℂ) ∉ (d.walls s).run '' Icc a b := by
    rintro ⟨q, hq, e⟩
    rcases eq_or_lt_of_le hq.1 with rfl | q1
    · rw [b1] at e
      exact absurd (Complex.ofReal_injective (OnePoint.coe_injective e)) hi.2.ne'
    rcases eq_or_lt_of_le hq.2 with rfl | q2
    · rw [b3] at e
      exact absurd (Complex.ofReal_injective (OnePoint.coe_injective e)) hi.1.ne
    have h9 : (d.walls s).run q ∈ half := by
      have : ((d.walls s).part a b).openTrace = (d.walls s).run '' Ioo a b := N15_1.openTrace_part' hS hpos.le a2 (a3.le.trans ht0.2.le)
      rw [this] at a6
      exact a6 ⟨q, ⟨q1, q2⟩, rfl⟩
    rw [e] at h9
    obtain ⟨c, hc, e'⟩ := h9
    have : c = ((z i : ℝ) : ℂ) := OnePoint.coe_injective e'
    rw [this] at hc
    exact lt_irrefl (0:ℝ) (by simpa using (show 0 < ((z i : ℝ) : ℂ).im from hc))
  obtain ⟨ε₁, he1, he2⟩ := miss_ball hK hzK
  set ε₂ := min ε₁ (min (z i - d.reading s b) (d.reading s a - z i)) with hε₂
  have e0 : 0 < ε₂ := lt_min he1 (lt_min (by linarith [hi.1]) (by linarith [hi.2]))
  have e1 : ε₂ ≤ ε₁ := min_le_left _ _
  have e2 : ε₂ ≤ z i - d.reading s b := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε₂ ≤ d.reading s a - z i := (min_le_right _ _).trans (min_le_right _ _)
  have h9 := h8 i (fun n hn => hint n (by rw [← hn]; exact ⟨by linarith [hzx.1], by linarith [hzx.2]⟩)) x r (2*r) hr0 (by linarith) hzx hint (by linarith)
    _ (ae_iff.1 a9) ε₂ e0
  obtain ⟨y', hy', hyz, h10⟩ := h9
  rw [mem_ofPred_eq, not_not] at hy'
  have rb : (value ((d.walls s).run b)).re = d.reading s b := rfl
  have ra : (value ((d.walls s).run a)).re = d.reading s a := rfl
  rw [rb, ra] at hy'
  obtain ⟨B', v₀, hv₀, r', hr', c1, c2, c3, c4⟩ := hy' ⟨by linarith [(abs_lt.1 hyz).1], by linarith [(abs_lt.1 hyz).2]⟩
  have hjn : B'.finish = ((d.walls s).part v₀ r').start := c2.trans (N60_4Fin.part_start _ _ _).symm
  have hout : ((d.walls s).part v₀ r').start ∉ pt '' Metric.closedBall ((z i : ℝ) : ℂ) ε₂ := fun hc => by
    rw [N60_4Fin.part_start] at hc
    exact disjoint_left.1 he2 (image_mono (Metric.closedBall_subset_closedBall e1) hc) ⟨v₀, Ioo_subset_Icc_self hv₀, rfl⟩
  have hA' : ((d.walls s).part v₀ r').trace ⊆ closure half := by
    rw [N15_1.trace_part _ (hpos.trans hv₀.1).le (by linarith [hv₀.2, hr'.1]) hr'.2.le]
    rintro _ ⟨q, hq, rfl⟩
    exact hA ⟨q, ⟨(hpos.trans hv₀.1).le.trans hq.1, hq.2.trans hr'.2.le⟩, rfl⟩
  have htr : (B'.join ((d.walls s).part v₀ r')).trace ⊆ closure half := by
    rw [N53_2Fin.trace_join_on hjn]; exact union_subset c3 hA'
  rw [← hd.W, ← hd.field] at h10
  obtain ⟨B, v, hv, f1, f2, f3, f4, f5⟩ := h10 _ ((N31_6.start_join hjn).trans c1) (c4.mono inter_subset_right fun _ _ _ _ h => h) htr fun hc =>
    hout (hc (by rw [N53_2Fin.trace_join_on hjn]; exact Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩))
  obtain ⟨E, g1, g2, g3, g4⟩ := caught hjn hv f4 hout
  have hBE : B.finish = E.start := f2.trans g1.symm
  rw [g4, ← N8_2Fin.join_assoc' hBE g2] at f5
  refine ⟨B.join E, v₀, hv₀, r', hr', (N31_6.start_join hBE).trans f1, (N31_6.finish_join hBE).trans (g2.trans (N60_4Fin.part_start _ _ _)), ?_,
    hpull (2*r) (by linarith) _ _ _ _ subset_rfl f5⟩
  rw [N53_2Fin.trace_join_on hBE]
  exact union_subset f3 (g3.trans htr)

/-- **`ProbeStep` from the steps.** -/
theorem probeStep_of (h0 : GeoStep) (h1 : SeenStep) (h2 : GateAeStep) (h3 : TrapStep) : ProbeStep := by
  intro p hF w T hT z _
  have hK : 4 < p.K := hF.1.1
  have hl : 0 < lam (dual p.K) := div_pos Real.pi_pos (Real.sqrt_pos.2 (flow hF).1)
  have h4 : ∀ (s : Side) (j : ℕ), ∀ᵐ u ∂one p w, 1 ≤ j → 0 < gap p s j → gap p s j / lam (dual p.K) - 2 ∈ Ioo (-2 : ℝ) 0 → _ := fun s j => by
    by_cases h : 1 ≤ j ∧ 0 < gap p s j ∧ gap p s j / lam (dual p.K) - 2 ∈ Ioo (-2 : ℝ) 0
    · exact (probe_key h1 h2 h3 hF w hT z s h.1 h.2.1 h.2.2).mono fun u h _ _ _ => h
    · exact ae_of_all _ fun u a b c => absurd ⟨a, b, c⟩ h
  filter_upwards [h0 p hF w, h4 .left |> ae_all_iff.2, h4 .right |> ae_all_iff.2] with u a1 a2 a3 d hd s j hj hg t ht hacc
  have h5 : gap p s j ∈ Ioo 0 (2 * lam p.K) := ((a1 d hd).1 s j hj (fun hr hs h1 => by
    subst hs; subst h1
    have : gap p .left 1 = 0 := by
      show ((1:ℕ):ℝ) * p.r - p.a₀ = 0
      rw [hr]; push_cast; ring
    linarith) ⟨t, ht⟩).1
  have h6 : lam p.K ≤ lam (dual p.K) := by
    rw [N55_1Fin.lam_dual hK]
    have : 4 / p.K ≤ 1 := (div_le_one (by linarith)).2 hK.le
    nlinarith
  have h7 : gap p s j / lam (dual p.K) - 2 ∈ Ioo (-2 : ℝ) 0 := by
    have b1 : 0 < gap p s j / lam (dual p.K) := div_pos hg hl
    have b2 : gap p s j / lam (dual p.K) < 2 := (div_lt_iff₀ hl).2 (by linarith [h5.2])
    exact ⟨by linarith, by linarith⟩
  cases s with
  | left => exact a2 j hj hg h7 d hd t ht hacc
  | right => exact a3 j hj hg h7 d hd t ht hacc

end IGBlueprint.Lib.N72_4Fin
