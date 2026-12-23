import IGBlueprint.Lib.N37_4FinBnkCutCpl
import IGBlueprint.Lib.N37_4FinBnkCutWin
import IGBlueprint.Lib.N37_4FinBnkStp

/-!
# Node 37.4: the step `CutStep`

`cut_plane`: for almost every field of the plane, if the first ray is free at a rational time `s`, there is a shift `ψ = c (1 - χ n)` which vanishes
near the closed window, so that the first ray of the shifted field is the same until `s` and stays off the closed window after `s`. The shifted
field is coupled with the same sample in the domain, so the pair of the shifted field is a twin of this sample (`coupled_twins`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N29_8Prop (Twin Pl PairOk exists_plane)
open IGBlueprint.Lib.N28_4Fin (Pr cw Nice plaw isProb_plaw nf measurable_nf law_nf compact_cw)
open IGBlueprint.Lib.N22_1Fin (slide dirFld slide_slide measurable_slide map_slide)

/-- The shift by `f (1 - χ)`. -/
def offT (f χ : zsSub ((⊤ : Opens ℂ) : Set ℂ)) : zsSub ((⊤ : Opens ℂ) : Set ℂ) := f + (-1 : ℝ) • mulT f χ

theorem offT_zero {f χ : zsSub ((⊤ : Opens ℂ) : Set ℂ)} {z : ℂ} (h : χ.1 z = 1) : (offT f χ).1 z = 0 := by
  show f.1 z + (-1) * (f.1 z * χ.1 z) = 0
  rw [h]; ring

/-- **The cut-off does not change the new ray** if it stays off the closed window after the time `s`. -/
theorem cut_eq {C : Set ℂ} (hC : IsCompact C)
    {χ : ℕ → zsSub ((⊤ : Opens ℂ) : Set ℂ)} (hχ : ∀ n, tsupport (χ n).1 ⊆ Metric.thickening (1 / (n + 1 : ℝ)) C)
    {f : zsSub ((⊤ : Opens ℂ) : Set ℂ)} {a b : PlaneRay} {b' : ℕ → PlaneRay} {s : ℝ} (hn : Nice b)
    (hf : tsupport f.1 ⊆ a.outside s) (h1 : ∀ t ≤ s, b.η t = a.η t) (h2 : ∀ t > s, b.η t ∉ C) (h3 : a.η s ∉ C)
    (h4 : ∀ n T, tsupport ((-1 : ℝ) • mulT f (χ n)).1 ⊆ b.outside T → ∀ t ≤ T, (b' n).η t = b.η t) :
    ∃ n, (b' n).η = b.η := by
  have hc : Continuous b.η := hn.full.st.1.2.1
  have h5 : IsClosed (b.η '' Ici s) := by
    refine isClosed_of_closure_subset fun z hz => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hn.top (Bornology.isBounded_def.1 (Metric.isBounded_ball (x := (0 : ℂ)) (r := ‖z‖ + 1))))
    have h7 : b.η '' Ici s ⊆ b.η '' Icc s N ∪ (Metric.ball (0 : ℂ) (‖z‖ + 1))ᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      rcases le_total t N with h | h
      · exact Or.inl ⟨t, ⟨ht, h⟩, rfl⟩
      · exact Or.inr (hN t h)
    rcases closure_minimal h7 ((isCompact_Icc.image hc).isClosed.union Metric.isOpen_ball.isClosed_compl) hz with ⟨t, ht, h⟩ | h
    · exact ⟨t, ht.1, h⟩
    · exact absurd (mem_ball_zero_iff.2 (lt_add_one _)) h
  have h6 : Disjoint C (b.η '' Ici s) := by
    rw [disjoint_right]
    rintro _ ⟨t, ht, rfl⟩
    rcases (show s ≤ t from ht).eq_or_lt with rfl | h
    · rw [h1 _ le_rfl]; exact h3
    · exact h2 t h
  obtain ⟨δ, hδ, hd⟩ := h6.exists_thickenings hC h5
  obtain ⟨n, hn1⟩ := exists_nat_one_div_lt hδ
  refine ⟨n, funext fun t => h4 n t (fun z hz => ?_) t le_rfl⟩
  have hz0 : tsupport ((-1 : ℝ) • mulT f (χ n)).1 ⊆ tsupport (mulT f (χ n)).1 := closure_mono fun z (hz : (-1 : ℝ) * (mulT f (χ n)).1 z ≠ 0) =>
    (mul_ne_zero_iff.1 hz).2
  have hz1 := hz0 hz
  obtain ⟨hz2, hz3⟩ := supp_mulT _ _ hz1
  rintro (rfl | ⟨u, hu, rfl⟩)
  · exact hf hz2 (Or.inl rfl)
  rcases le_total u s with h | h
  · rw [h1 u h] at hz2; exact hf hz2 (Or.inr ⟨u, h, rfl⟩)
  · exact disjoint_left.1 hd (Metric.thickening_mono hn1.le C (hχ n hz3)) (Metric.self_subset_thickening hδ _ ⟨u, h, rfl⟩)

variable {p : Seed} {θ : Fin 2 → ℝ} {S : Fin 2 → PlaneField → Ray} {e : Fin 2 → PlaneField → PlaneRay}

theorem supp_smc {O : Set ℂ} {c : Ix →₀ ℤ} (h : c ∈ ixIn O) : tsupport (sm c).1 ⊆ O :=
  (supp_sm c).trans (iUnion₂_subset fun j hj => (supp_fam j).trans (h j hj))

/-- **The shifted field in the plane.** -/
theorem cut_plane (hP : PlaneMiss) (hpl : Pl p θ S e) (hp : p.good) (hk : flowing p.q) (i : Finset (ℕ × ℕ))
    {χ : ℕ → zsSub ((⊤ : Opens ℂ) : Set ℂ)}
    (hχ : ∀ n, tsupport (χ n).1 ⊆ Metric.thickening (1 / (n + 1 : ℝ)) (closure (points (cw i)))) :
    ∀ᵐ g ∂plaw p, ∀ s : ℚ, (e 0 g).η s ∉ closure (points (cw i)) → Free (e 0 g) s (cw i) → ∃ (c : Ix →₀ ℤ) (n : ℕ),
      (∀ t ≤ (s : ℝ), (e 0 (bump p (offT (sm c) (χ n)) g)).η t = (e 0 g).η t) ∧
        ∀ t > (s : ℝ), (e 0 (bump p (offT (sm c) (χ n)) g)).η t ∉ closure (points (cw i)) := by
  have hr := N21_2.seed_r_pos hp
  obtain ⟨F, hF⟩ := N29_2Closed.exists_planeVersion_of_good @N27_5Closed.n27_5 N28_2Proof.n28_2 hp hk.2
  have a1 : ∀ᵐ g ∂plaw p, F (nf p.r 0 (θ 0 * p.σ) g) = e 0 g := by
    have := hF.2
    rw [← (hpl.law 0).2] at this
    exact ae_of_ae_map (hpl.law 0).1 this
  have a2 : ∀ᵐ g ∂plaw p, ∀ (c : Ix →₀ ℤ) (n : ℕ), F (nf p.r 0 (θ 0 * p.σ) (bump p (offT (sm c) (χ n)) g)) =
      e 0 (bump p (offT (sm c) (χ n)) g) := ae_all_iff.2 fun c => ae_all_iff.2 fun n => ae_bump hp _ a1
  have b1 : ∀ᵐ y ∂wpField p.r, ∀ (c : Ix →₀ ℤ) (n : ℕ), Nice (F (slide (dirFld ⊤ (sm c) 1) y)) ∧ ∀ T,
      tsupport ((-1 : ℝ) • mulT (sm c) (χ n)).1 ⊆ (F (slide (dirFld ⊤ (sm c) 1) y)).outside T →
        ∀ t ≤ T, (F (slide (dirFld ⊤ (offT (sm c) (χ n)) 1) y)).η t = (F (slide (dirFld ⊤ (sm c) 1) y)).η t := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun n => ?_
    have h1 := plane_shift hp hk.2 hF ((-1 : ℝ) • mulT (sm c) (χ n))
    have hac : (wpField p.r).map (slide (dirFld ⊤ (sm c) 1)) ≪ wpField p.r := by
      rw [map_slide hr (sm c) 1]; exact withDensity_absolutelyContinuous _ _
    filter_upwards [ae_of_ae_map (measurable_slide hr _).aemeasurable (hac.ae_le h1)] with y hy
    refine ⟨hy.1, fun T hT => ?_⟩
    have h2 := hy.2.2 T (Or.inl hT)
    rwa [slide_slide hr, ← dir_add] at h2
  have b2 : ∀ᵐ y ∂wpField p.r, ∀ s : ℚ, (F y).η s ∉ closure (points (cw i)) → Free (F y) s (cw i) → ∃ c ∈ ixIn ((F y).exterior s),
      (∀ t ≤ (s : ℝ), (F (slide (dirFld ⊤ (sm c) 1) y)).η t = (F y).η t) ∧
        ∀ t > (s : ℝ), (F (slide (dirFld ⊤ (sm c) 1) y)).η t ∉ closure (points (cw i)) := ae_all_iff.2 fun s => hP p F hp hk hF s i
  have h3 := b1.and b2
  rw [← law_nf hp 0 (θ 0 * p.σ)] at h3
  filter_upwards [a1, a2, ae_of_ae_map (measurable_nf _ _ _).aemeasurable h3, hpl.ok] with g g1 g2 ⟨g3, g4⟩ ⟨k, g5⟩ s hs hfr
  rw [g1] at g4
  obtain ⟨c, hc, c1, c2⟩ := g4 s hs hfr
  have hm : ∀ n, F (slide (dirFld ⊤ (offT (sm c) (χ n)) 1) (nf p.r 0 (θ 0 * p.σ) g)) = e 0 (bump p (offT (sm c) (χ n)) g) := fun n => by
    rw [← g2 c n]; exact congrArg F (move_bump hp _ g _).symm
  obtain ⟨n, hn⟩ := cut_eq (b' := fun n => e 0 (bump p (offT (sm c) (χ n)) g)) (compact_cw i) hχ (g3 c 0).1
    ((supp_smc hc).trans (N21_3.exterior_subset_outside (N21_2Fin.rd (g5.fine 0).gen s))) c1 c2 hs
    fun n T hT t ht => by rw [← hm n]; exact (g3 c n).2 T hT t ht
  refine ⟨c, n, fun t ht => ?_, fun t ht => ?_⟩
  · rw [show (e 0 (bump p (offT (sm c) (χ n)) g)).η = _ from hn]; exact c1 t ht
  · rw [show (e 0 (bump p (offT (sm c) (χ n)) g)).η = _ from hn]; exact c2 t ht

/-- **`CutStep`.** -/
theorem cutStep : CutStep := by
  intro hP hL p U Ω _ d m P hd Q hQ
  obtain ⟨hp, hk, hU, h0, h01, h1, hg⟩ := hd
  have hdf : d.θ 1 - d.θ 0 ∈ Ioo 0 (p.r / p.σ) := ⟨by linarith, by linarith⟩
  have := isProb_plaw hp
  have hr := N21_2.seed_r_pos hp
  rw [ae_all_iff]; intro i
  rw [ae_all_iff]; intro j
  rw [ae_all_iff]; intro k
  by_cases hc : Pr (cw i) (cw j) ∧ Pr (cw j) (cw k) ∧ insideCompactly (cw k) U
  swap
  · exact ae_of_all _ fun _ h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc
  obtain ⟨hij, hjk, hkU⟩ := hc
  obtain ⟨S, e, hpl⟩ := exists_plane @N27_5Closed.n27_5 N28_2Proof.n28_2 planeGraphs hp hk.2 hdf
  have hkU' : cw k ≤ U := subset_closure.trans hkU.2
  have hjk' : cw j ≤ cw k := subset_closure.trans hjk.2.2.2.1.2
  obtain ⟨J, hJ, hJ1, hJ2, hJx, hJe⟩ := exists_coupled hp hU hg ⟨0, hjk' hjk.1⟩ hkU
  obtain ⟨O, χ, hO⟩ := near_windows (compact_cw i) hij.2.1.closure (cw j).isOpen hij.2.2.2.1.2
  have hOk : ∀ n, O n ≤ cw k := fun n => (subset_closure.trans (hO n).2.2.2.1).trans hjk'
  have hB : ∀ ψ, Measurable (bump p ψ) := fun ψ =>
    (N21_2.measurable_rep hr).comp ((N21_2.measurable_reduce _).comp (N25_2.measurable_add_fld _))
  have t1 := coupled_twins hpl hp hk.2 hU hg hdf hjk hkU (D := id) measurable_id (by rwa [Measure.map_id]) (by rwa [Measure.map_id]) hJe
  have t2 : ∀ᵐ z ∂J, ∀ (c : Ix →₀ ℤ) (n : ℕ), ∃ M, Twin p (d.θ 0) (d.θ 1) (d.h z.1) (d.γ z.1 0) (d.γ z.1 1) (cw i)
      (e 0 (bump p (offT (sm c) (χ n)) z.2)) ((S 0 (bump p (offT (sm c) (χ n)) z.2)).companion (S 1 (bump p (offT (sm c) (χ n)) z.2)))
      ((S 0 (bump p (offT (sm c) (χ n)) z.2)).groundField p (bump p (offT (sm c) (χ n)) z.2)) M := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun n => ?_
    set ψ := offT (sm c) (χ n)
    have hm : Measurable fun z : Ω × PlaneField => (z.1, bump p ψ z.2) := measurable_fst.prodMk ((hB ψ).comp measurable_snd)
    have e1 : (J.map fun z : Ω × PlaneField => (z.1, bump p ψ z.2)).map Prod.fst = P := by
      rw [Measure.map_map measurable_fst hm, ← hJ1]; rfl
    have e2 : (J.map fun z : Ω × PlaneField => (z.1, bump p ψ z.2)).map Prod.snd ≪ plaw p := by
      rw [Measure.map_map measurable_snd hm]
      have e3 : (J.map Prod.snd).map (bump p ψ) = J.map (Prod.snd ∘ fun z : Ω × PlaneField => (z.1, bump p ψ z.2)) := by
        rw [Measure.map_map (hB ψ) measurable_snd]; rfl
      rw [← e3]
      exact (hJ2.map (hB ψ)).trans (bump_ac hp ψ)
    refine (coupled_twins hpl hp hk.2 hU hg hdf ⟨hij.1, hij.2.1, (hO n).2.1, ⟨compact_cw i, (hO n).1⟩, (hO n).2.2.1⟩
      ⟨(hO n).2.2.1, (hO n).2.2.2.1.trans (hjk'.trans hkU')⟩ hm e1 e2 ?_).mono fun z hz => hz.2.2
    exact hJe.mono fun z hz => bump_near hp (fun w hw => offT_zero ((hO n).2.2.2.2.1 w hw)) (rel_mono hkU' (hOk n) hz)
  have t3 : ∀ᵐ g ∂plaw p, ∀ (c : Ix →₀ ℤ) (n : ℕ), Q (e 0 (bump p (offT (sm c) (χ n)) g)).sequence
      ((S 0 (bump p (offT (sm c) (χ n)) g)).companion (S 1 (bump p (offT (sm c) (χ n)) g)))
      ((S 0 (bump p (offT (sm c) (χ n)) g)).groundField p (bump p (offT (sm c) (χ n)) g)) := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun n => ae_bump hp _ (q := fun g => Q (e 0 g).sequence ((S 0 g).companion (S 1 g))
      ((S 0 g).groundField p g)) ?_
    filter_upwards [hQ _ _ _ (pair_of_pl hpl hp), hpl.ok] with g h2 ⟨n, h3⟩
    have h5 : (S 0 g).ground = (e 0 g).sequence := by
      have h6 : S 0 g = ((e 0 g).addIndex (n 0)).sequence := h3.ray 0
      rw [h6]; exact N29_7Fin.ground_sequence (h3.nice 0) _
    rw [← h5]; exact h2
  have t4 := cut_plane hP hpl hp hk i fun n => (hO n).2.2.2.2.2
  have key : ∀ᵐ z ∂J, ∀ e₀ B₀ g₀ M₀, Twin p (d.θ 0) (d.θ 1) (d.h z.1) (d.first z.1) (d.second z.1) (cw j) e₀ B₀ g₀ M₀ →
      ∀ T, (∀ u < T, e₀.η u ∈ points (cw j)) → e₀.η T ∉ points (cw j) → Free e₀ T (cw i) →
        ∃ e B g M, Twin p (d.θ 0) (d.θ 1) (d.h z.1) (d.first z.1) (d.second z.1) (cw i) e B g M ∧ Q e.sequence B g ∧
          (∀ t ≤ T, e.η t = e₀.η t) ∧ ∀ t ≥ T, e.η t ∉ closure (points (cw i)) := by
    filter_upwards [t1, t2, ae_of_ae_map measurable_snd.aemeasurable (hJ2.ae_le (t3.and t4)),
      ae_of_ae_map measurable_snd.aemeasurable (hJ2.ae_le hpl.ok)] with z ⟨z1, z2, _⟩ z3 ⟨z4, z5⟩ ⟨n₀, z6⟩ e₀ B₀ g₀ M₀ tw T h1 h2 h3
    have hf := z6.fine 0
    obtain ⟨k1, k2, k3⟩ := fst_eq_of_same z1 z2 (z6.nice 0).full.st.1.2.1 tw h1 h2
    have htr : e₀.trace T = (e 0 z.2).trace T := by
      show insert 0 (e₀.η '' Iic T) = insert 0 ((e 0 z.2).η '' Iic T)
      exact congrArg _ (image_congr fun t (ht : t ≤ T) => k1 t ht)
    have h4 : Free (e 0 z.2) T (cw i) := by
      obtain ⟨γ, a1, a2, a3, a4⟩ := h3
      exact ⟨γ, a1, a2.trans (k1 T le_rfl), a3, fun s hs => ⟨(a4 s hs).1, by rw [← htr]; exact (a4 s hs).2⟩⟩
    have hij' : closure (points (cw i)) ⊆ points (cw j) := hij.2.2.2.1.2
    obtain ⟨δ, hδ, h5⟩ := hL (e 0 z.2) hf.gen T (cw i) ((compact_cw i).isBounded.subset subset_closure) (hf.ne T)
      (fun h => k2 (hij' h)) (fun u hu h => k2 (h ▸ k3 u hu)) h4
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (lt_add_of_pos_right T hδ)
    obtain ⟨h6, h7⟩ := h5 s ⟨hs1, hs2⟩
    obtain ⟨c, n, c1, c2⟩ := z5 s (h7 s ⟨hs1.le, le_rfl⟩) h6
    obtain ⟨M, hM⟩ := z3 c n
    refine ⟨_, _, _, M, hM, z4 c n, fun t ht => (c1 t (ht.trans hs1.le)).trans (k1 t ht).symm, fun t ht => ?_⟩
    rcases le_or_gt t (s : ℝ) with h8 | h8
    · rw [c1 t h8]; exact h7 t ⟨ht, h8⟩
    · exact c2 t h8
  exact (hJx _ key).mono fun x ⟨_, hx⟩ _ _ _ => hx

end IGBlueprint.Lib.N37_4Fin
