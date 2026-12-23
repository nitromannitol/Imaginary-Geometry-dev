import IGBlueprint.Lib.N31_9FinCut
import IGBlueprint.Lib.N31_9FinLow
import IGBlueprint.Lib.N31_9FinRef

/-!
# Node 31.9: two integers far apart do not come together

`no_fork`: two fields have the same geometries of the rays from the points of a disc. Then it is not possible that the difference of
the integers has exactly two values with a distance of at least three, both from points which are arbitrarily close to each other.
The rays from two such points cost an energy of order `log (1/ε)`, and by the lattice law the product of the conditional masses of the
integers of the two fields is at most `exp (-c log (1/ε))` (`pair_bound`). But finitely many rays determine all integers on their
components, so these masses do not go to zero along the number of rays (`mass_point`, `recur`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N31_9Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin

/-- The function `D` has exactly two values on the list, they are far apart, and they are taken arbitrarily close to each other. -/
def Fork (u : ℕ → ℂ) (D : ℕ → ℤ) : Prop :=
  ∃ c c' : ℤ, 3 ≤ c' - c ∧ (∀ i, D i = c ∨ D i = c') ∧ ∀ ε : ℝ, 0 < ε → ∃ i j, dist (u i) (u j) < ε ∧ D i = c ∧ D j = c'

variable {U : Window} {m : ℂ → ℝ} {k θ : ℝ} {u : ℕ → ℂ} {G : ℕ → Fld U → Ray} {N : ℕ} {f g : Fld U}

/-- A function of a charge of the lattice is free, too. -/
theorem free_of {a b : Charges N} (hU : U ≠ ⊤) (ha : a ∈ (run m k θ u G N).free f) (φ : ℤ → ℤ) (hb : ∀ i, b i = φ (a i)) :
    b ∈ (run m k θ u G N).free f :=
  ⟨fun i hi => absurd (N30_5FinFam.fam_active i) hi, fun i j hij => by rw [hb, hb, ha.2.1 i j hij], fun h => absurd h hU⟩

/-- **The bound for two fields with the same record.** -/
theorem pair_bound (hU : U ≠ ⊤) (hf : Reg k u G f) {ν : Measure (Charges N)}
    (hν : latticeLaw (sd k).r ((run m k θ u G N).lattice f ((run m k θ u G N).stages f))
      (limitingCost U ((run m k θ u G N).stages f)) ((run m k θ u G N).J f) ν)
    (h1 : ν {(run m k θ u G N).J f} ≠ 0) (h2 : ν {(run m k θ u G N).J g} ≠ 0) {c c' : ℤ} (h3 : 3 ≤ c' - c)
    (hD : ∀ i, ix u G f i - ix u G g i = c ∨ ix u G f i - ix u G g i = c') {i j : Fin N} {ε s : ℝ} (hε : 0 < ε) (hεs : ε < s)
    (hij : dist (u i) (u j) < ε) (hi : ix u G f i - ix u G g i = c) (hj : ix u G f j - ix u G g j = c')
    (hc : closedBall (u i) s ⊆ points U) :
    (ν {(run m k θ u G N).J f}).toReal * (ν {(run m k θ u G N).J g}).toReal ≤
      Real.exp (-((sd k).r ^ 2 / 3 * (Real.log (s / ε) / (4 * π ^ 2)))) := by
  set r := run m k θ u G N with hr
  set d : Charges N := r.J g - r.J f with hd
  have hs : 0 < s := hε.trans hεs
  have e1 : r.J f + d = r.J g := by rw [hd]; abel
  have hdi : ∀ l, d l = -(ix u G f l - ix u G g l) := fun l => by
    show r.J g l - r.J f l = _
    rw [run_J hU, run_J hU]; ring
  have hdB : d ∈ r.lattice f (r.stages f) := (hν.2.1 d).1 (by rw [e1]; exact pos_iff_ne_zero.2 h2)
  have h0B : (0 : Charges N) ∈ r.lattice f (r.stages f) := (hν.2.1 0).1 (by rw [add_zero]; exact pos_iff_ne_zero.2 h1)
  have hmono : ∀ i, Monotone fun t => r.stages f t i := fun i => stage_mono hf i
  obtain ⟨φ, p1, p2, p3, p4⟩ := cost_split hmono hdB.2 (c := -c') (c' := -c) (by omega) fun l => by
    rw [hdi]
    rcases hD l with h | h
    · right; rw [h]
    · left; rw [h]
  have hval : (φ (d i) : ℝ) - φ (d j) = 1 := by
    rw [hdi, hdi, hi, hj, p1]; push_cast; ring
  rw [← e1]
  refine weight hν h0B hdB (v := fun l => φ (d l)) (v' := fun l => d l - φ (d l))
    ⟨free_of hU hdB.1 φ fun _ => rfl, p2⟩ ⟨free_of hU hdB.1 (fun n => n - φ n) fun _ => rfl, p3⟩ (funext fun l => ?_) (p4 _ ?_)
  · show φ (d l) + (d l - φ (d l)) = d l
    ring
  obtain ⟨t₁, ht₁⟩ := stage_out (hf i).1 hs hc
  obtain ⟨t₂, ht₂⟩ := stage_out (hf j).1 hs hc
  refine ⟨max t₁ t₂, fun t ht q hq => ?_⟩
  have val : ∀ l, ∀ w ∈ (Ray.geometry U (u l) (G l f) t).finiteTrace, ∀ hl : l < N, q w = φ (d ⟨l, hl⟩) := fun l w hw hl => by
    obtain ⟨V, -, hV, hVe⟩ := hq.2.2.2 ⟨l, hl⟩
    exact hVe (hV ((stages_eq f t ⟨l, hl⟩).symm ▸ hw))
  obtain ⟨p, hp, hps⟩ := ht₁ t ((le_max_left _ _).trans ht)
  obtain ⟨p', hp', hps'⟩ := ht₂ t ((le_max_right _ _).trans ht)
  have h := N30_3FinCir.circle_bound (points U) q (u i) ε s (φ (d i)) (φ (d j)) U.isOpen hq.1 hq.2.1 hε hεs
    (ball_subset_closedBall.trans hc)
    (fun ρ hρ => by
      obtain ⟨w, hw, hwE⟩ := N30_3FinJn.meets_sphere (N30_5Fin.stage_conn (hf i).1 t) hρ
        ⟨u i, mem_ball_self hε, N30_5Fin.stage_seed (hf i).1 t⟩ hp hps
      exact ⟨w, hw, val i w hwE i.2⟩)
    (fun ρ hρ => by
      obtain ⟨w, hw, hwE⟩ := N30_3FinJn.meets_sphere (N30_5Fin.stage_conn (hf j).1 t) hρ
        ⟨u j, by rw [mem_ball, dist_comm]; exact hij, N30_5Fin.stage_seed (hf j).1 t⟩ hp' hps'
      exact ⟨w, hw, val j w hwE j.2⟩)
  rwa [hval, one_pow, one_mul] at h

/-- **Finitely many integers determine the others.** -/
theorem mass_point (hf : Reg k u G f) {ν : Measure (Charges N)}
    (hν : latticeLaw (sd k).r ((run m k θ u G N).lattice f ((run m k θ u G N).stages f))
      (limitingCost U ((run m k θ u G N).stages f)) ((run m k θ u G N).J f) ν) {M : ℕ} (hM : M ≤ N)
    (hub : ∀ i, ∃ j < M, ∃ y, y ∈ Ray.rangeAt U (u i) (G i f) ∧ y ∈ Ray.rangeAt U (u j) (G j f)) :
    ν {a | ∀ i : Fin N, (i : ℕ) < M → a i = (run m k θ u G N).J f i} ≤ ν {(run m k θ u G N).J f} := by
  set r := run m k θ u G N with hr
  set A : Set (Charges N) := {a | ∀ i : Fin N, (i : ℕ) < M → a i = r.J f i} with hA
  have h0 : ν (⋃ a ∈ A \ {r.J f}, {a}) = 0 := by
    refine (measure_biUnion_null_iff (Set.to_countable _)).2 fun a ha => ?_
    by_contra hne
    refine ha.2 (funext fun i => ?_)
    have h1 : a - r.J f ∈ r.lattice f (r.stages f) := (hν.2.1 _).1 (by
      rw [show r.J f + (a - r.J f) = a by abel]; exact pos_iff_ne_zero.2 hne)
    obtain ⟨j, hj, y, hy, hy'⟩ := hub i
    have h2 := lattice_touch hf h1 (i := i) (j := ⟨j, hj.trans_le hM⟩) hy hy'
    have h3 := ha.1 ⟨j, hj.trans_le hM⟩ hj
    rw [Pi.sub_apply, Pi.sub_apply, h3, sub_self] at h2
    exact sub_eq_zero.1 h2
  calc ν A ≤ ν ({r.J f} ∪ ⋃ a ∈ A \ {r.J f}, {a}) := measure_mono fun a ha => by
        by_cases h : a = r.J f
        · exact Or.inl h
        · exact Or.inr (mem_iUnion₂.2 ⟨a, ⟨ha, h⟩, rfl⟩)
    _ ≤ ν {r.J f} + 0 := (measure_union_le _ _).trans (add_le_add le_rfl h0.le)
    _ = ν {r.J f} := add_zero _

/-- **Two fields with the same geometries have no fork.** -/
theorem no_fork {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (H : Ref U m k θ u G) {o : ℂ} {s : ℝ} (hs : 0 < s)
    (ho : insideCompactly (ballWin o (6 * s)) U) (hu : ∀ i, u i ∈ ball o s)
    (hex : ∀ᵐ f ∂gffLaw U m, finiteExits U u (fun i => G i f) o s) {h₁ h₂ : Ω → Fld U} (l₁ : HasLawOn P h₁ (gffLaw U m))
    (l₂ : HasLawOn P h₂ (gffLaw U m))
    (hg : ∀ᵐ x ∂P, ∀ i, Ray.geometry U (u i) (G i (h₁ x)) = Ray.geometry U (u i) (G i (h₂ x))) :
    ∀ᵐ x ∂P, ¬ Fork u fun i => ix u G (h₁ x) i - ix u G (h₂ x) i := by
  have hU : U ≠ ⊤ := H.mean.2.1
  have := H.prob
  choose K hK hKl using fun N => H.run_law N
  have hKp : ∀ᵐ f ∂gffLaw U m, ∀ N, K N ((run m k θ u G (N + 1)).Z f) {(run m k θ u G (N + 1)).J f} ≠ 0 := by
    refine ae_all_iff.2 fun N => ?_
    have h1 := (hK N).2.2.1.ae_eq_mk
    have h2 : Given (gffLaw U m) (run m k θ u G (N + 1)).Z (run m k θ u G (N + 1)).J ((hK N).2.2.1.mk (K N)) := by
      obtain ⟨a1, a2, a3, a4, a5⟩ := hK N
      refine ⟨a1, a2, a3.measurable_mk.aemeasurable, ?_, fun A B hA hB => ?_⟩
      · filter_upwards [h1, a4] with z hz hz'
        rw [← hz]; exact hz'
      · rw [a5 A B hA hB]
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [ae_of_ae_map a1 h1] with z hz
        rw [hz]
    filter_upwards [N30_3FinLi.pos_of_given h2 (hK N).2.2.1.measurable_mk, ae_of_ae_map (hK N).1 h1] with f h3 h4
    rw [h4]; exact h3
  -- the masses of the finitely many integers
  let B : ∀ M N : ℕ, (Fin M → ℤ) → Set (Charges (N + 1)) := fun M N b => {a | ∀ (i : Fin (N + 1)) (hi : (i : ℕ) < M), a i = b ⟨i, hi⟩}
  let κ : ∀ M : ℕ, Fld U → Fin M → ℤ := fun M f i => ix u G f i
  have low : ∀ {h : Ω → Fld U}, HasLawOn P h (gffLaw U m) → ∀ M b (δ : ℝ≥0∞), ∀ N ≥ 0,
      P {x | κ M (h x) = b ∧ K N ((run m k θ u G (N + 1)).Z (h x)) (B M N (κ M (h x))) < δ} ≤ δ := fun {h} hl M b δ N _ => by
    have h1 := given_low (hK N) (B := B M N b) (Set.to_countable _).measurableSet δ
    refine (measure_mono fun x hx => ?_).trans ((Measure.le_map_apply hl.1 _).trans (hl.2 ▸ h1))
    obtain ⟨h2, h3⟩ := hx
    refine ⟨fun i hi => ?_, h2 ▸ h3⟩
    rw [run_J hU, ← h2]
  have hlow := ae_all_iff.2 fun M => recur (low l₁ M) (low l₂ M)
  have pull : ∀ {q : Fld U → Prop}, (∀ᵐ f ∂gffLaw U m, q f) → ∀ᵐ x ∂P, q (h₁ x) ∧ q (h₂ x) := fun {q} hq =>
    (ae_of_ae_map l₁.1 (l₁.2.symm ▸ hq)).and (ae_of_ae_map l₂.1 (l₂.2.symm ▸ hq))
  filter_upwards [hlow, hg, pull H.reg, pull hex, pull hKp, pull (ae_all_iff.2 hKl)] with x hrec hgx ⟨r1, r2⟩ ⟨x1, x2⟩ ⟨n1, n2⟩ ⟨w1, w2⟩
    ⟨c, c', h3, hD, hF⟩
  have h2s : ball o s ⊆ ball o (2 * s) := ball_subset_ball (by linarith)
  obtain ⟨M₁, hM₁⟩ := exists_hub r1 (fun i => h2s (hu i)) x1
  obtain ⟨M₂, hM₂⟩ := exists_hub r2 (fun i => h2s (hu i)) x2
  obtain ⟨δ, hδ, hfr⟩ := hrec (max M₁ M₂)
  have hZ : ∀ N, (run m k θ u G N).Z (h₂ x) = (run m k θ u G N).Z (h₁ x) := fun N => run_same N r1 r2 hgx
  -- the two masses
  have mass : ∀ N, max M₁ M₂ ≤ N + 1 → δ ≤ K N ((run m k θ u G (N + 1)).Z (h₁ x)) (B (max M₁ M₂) N (κ _ (h₁ x))) ∧
      δ ≤ K N ((run m k θ u G (N + 1)).Z (h₂ x)) (B (max M₁ M₂) N (κ _ (h₂ x))) →
      δ ≤ K N ((run m k θ u G (N + 1)).Z (h₁ x)) {(run m k θ u G (N + 1)).J (h₁ x)} ∧
      δ ≤ K N ((run m k θ u G (N + 1)).Z (h₁ x)) {(run m k θ u G (N + 1)).J (h₂ x)} := fun N hN h => by
    have e : ∀ f, B (max M₁ M₂) N (κ _ f) ⊆ {a | ∀ i : Fin (N + 1), (i : ℕ) < max M₁ M₂ → a i = (run m k θ u G (N + 1)).J f i} :=
      fun f a ha i hi => by rw [run_J hU]; exact ha i hi
    refine ⟨h.1.trans ((measure_mono (e _)).trans (mass_point r1 (w1 N) hN fun i => ?_)), ?_⟩
    · obtain ⟨j, hj, h⟩ := hM₁ i
      exact ⟨j, hj.trans_le (le_max_left _ _), h⟩
    · rw [← hZ]
      refine h.2.trans ((measure_mono (e _)).trans (mass_point r2 (w2 N) hN fun i => ?_))
      obtain ⟨j, hj, h⟩ := hM₂ i
      exact ⟨j, hj.trans_le (le_max_right _ _), h⟩
  have hδ1 : δ ≠ ⊤ := by
    obtain ⟨N, h, hN⟩ := (hfr.and_eventually (eventually_ge_atTop (max M₁ M₂))).exists
    have := (w1 N).1
    exact ne_top_of_le_ne_top (measure_ne_top _ _) (mass N (by omega) h).1
  have hδ2 : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδ1
  have hr : 0 < (sd k).r :=
    mul_pos (by linarith [(good H.flow).2]) (div_pos Real.pi_pos (Real.sqrt_pos.2 H.flow.1))
  -- a small distance
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 < t ∧ Real.exp (-((sd k).r ^ 2 / 3 * (t / (4 * π ^ 2)))) < δ.toReal * δ.toReal := by
    have hπ := Real.pi_pos
    have h1 : Tendsto (fun t : ℝ => (sd k).r ^ 2 / 3 * (t / (4 * π ^ 2))) atTop atTop :=
      (tendsto_id.atTop_div_const (by positivity)).const_mul_atTop (by positivity)
    exact ((eventually_gt_atTop 0).and ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).eventually
      (gt_mem_nhds (mul_pos hδ2 hδ2)))).exists
  have hε : 0 < s * Real.exp (-t) := by positivity
  have hεs : s * Real.exp (-t) < s := mul_lt_of_lt_one_right hs (Real.exp_lt_one_iff.2 (by linarith))
  obtain ⟨i, j, hij, hi, hj⟩ := hF _ hε
  obtain ⟨N, h, hN⟩ := (hfr.and_eventually (eventually_ge_atTop (max (max M₁ M₂) (max i j)))).exists
  have hiN : i < N + 1 := by omega
  have hjN : j < N + 1 := by omega
  obtain ⟨m1, m2⟩ := mass N (by omega) h
  have hprob := (w1 N).1
  have hc : closedBall (u i) s ⊆ points U := fun v hv => ho.2 (subset_closure (by
    rw [N31_1Fin.points_ball, mem_ball]
    have h1 := mem_ball.1 (hu i)
    have h2 := mem_closedBall.1 hv
    linarith [dist_triangle v (u i) o]))
  have hb := pair_bound (g := h₂ x) hU r1 (w1 N) (n1 N) (by rw [← hZ]; exact n2 N) h3 hD (i := ⟨i, hiN⟩) (j := ⟨j, hjN⟩) hε hεs hij hi hj hc
  have hlog : Real.log (s / (s * Real.exp (-t))) = t := by
    rw [div_mul_cancel_left₀ hs.ne', Real.exp_neg, inv_inv, Real.log_exp]
  rw [hlog] at hb
  have q1 := ENNReal.toReal_mono (measure_ne_top _ _) m1
  have q2 := ENNReal.toReal_mono (measure_ne_top _ _) m2
  exact absurd (ht.trans_le ((mul_le_mul q1 q2 hδ2.le (hδ2.le.trans q1)).trans hb)) (lt_irrefl _)

end IGBlueprint.Lib.N31_9Fin
