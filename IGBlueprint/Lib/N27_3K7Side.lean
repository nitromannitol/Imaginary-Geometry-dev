import IGBlueprint.Lib.N27_3K7Corr
import IGBlueprint.Lib.N27_3K11

/-!
# Node 27.3, piece K7: one ray in the common chart

`side`: at a stopped ray, for almost every sample of the word with one far mark, the code of the line of the word
seen in the chart is the reading of every field which looks like the sample in the chart. `cod_move`: the code of a
translated path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K7

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_1Fin (phys kcap inest lch Logs Clear hat)
open IGBlueprint.Lib.N25_6Fin (tm)

theorem chi_pos {k : ℝ} (hk : flowing k) : 0 < chi k := by
  have h0 := Real.sqrt_pos.2 hk.1
  have h1 : √k < 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_lt_sqrt hk.1.le (by linarith [hk.2])
  show 0 < 2 / √k - √k / 2
  have h2 : 1 < 2 / √k := (one_lt_div h0).2 h1
  linarith

/-- The code depends on the path up to a time outside the region. -/
theorem cod_congr {p q : ℝ → ℂ} {S : ℝ} (hS : 0 ≤ S) {D : Set ℂ} (h : ∀ t ∈ Icc 0 S, p t = q t) (hD : p S ∉ D) :
    cod p 0 D = cod q 0 D := by
  have key : ∀ {p q : ℝ → ℂ}, (∀ t ∈ Icc 0 S, p t = q t) → p S ∉ D → ∀ b, cod p 0 D b → cod q 0 D b := by
    rintro p q h hD b ⟨t, h0, h1, h2⟩
    have h3 : t < S := by
      by_contra h3
      exact hD (h2 S ⟨hS, not_lt.1 h3⟩)
    exact ⟨t, h0, by rw [← h t ⟨h0, h3.le⟩]; exact h1, fun s hs => by
      rw [← h s ⟨hs.1, hs.2.trans h3.le⟩]; exact h2 s hs⟩
  funext b
  exact propext ⟨key h hD b, key (fun t ht => (h t ht).symm) (by rw [← h S ⟨hS, le_rfl⟩]; exact hD) b⟩

/-- **Codes of translated paths.** -/
def sft (z : ℂ) (c : Cd) : Cd := fun b => ∃ b' : ℚ × ℚ × ℚ, (∀ w ∈ rb b', w + z ∈ rb b) ∧ c b'

theorem measurable_sft (z : ℂ) : Measurable (sft z) := by
  refine measurable_pi_iff.2 fun b => measurableSet_setOfPred.1 ?_
  have : {c : Cd | sft z c b} = ⋃ b' : ℚ × ℚ × ℚ, {c : Cd | (∀ w ∈ rb b', w + z ∈ rb b) ∧ c b'} := by
    ext c; simp [sft]
  rw [this]
  refine .iUnion fun b' => ?_
  exact (MeasurableSet.const (∀ w ∈ rb b', w + z ∈ rb b)).inter (measurableSet_setOfPred.2 (measurable_pi_apply b'))

theorem cod_move (p : ℝ → ℂ) (τ : ℝ) (z : ℂ) (D : Set ℂ) :
    cod (fun t => p t + z) τ D = sft z (cod p τ ((· + z) ⁻¹' D)) := by
  funext b
  refine propext ⟨?_, ?_⟩
  · rintro ⟨t, h0, h1, h2⟩
    have ho : IsOpen ((· + z) ⁻¹' rb b) := isOpen_ball.preimage (by fun_prop)
    obtain ⟨b', h3, h4⟩ := exists_rb ho (z := p t) h1
    exact ⟨b', fun w hw => h4 (subset_closure hw), t, h0, h3, h2⟩
  · rintro ⟨b', h3, t, h0, h1, h2⟩
    exact ⟨t, h0, h3 _ h1, h2⟩

/-- **One ray in the chart.** -/
theorem side {k : ℝ} (hk : flowing k) {V : Window} {e : PlaneRay} {τ T : ℝ} {z : ℂ} {C : GateChart} {o : Opening}
    {c : ℝ} {G k₀ : ℂ → ℂ} {δ : ℝ} {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} {m : ℤ} (S : Spot k V e τ T z C 0 o c G k₀ δ ℓ₁ ℓ₂ ℓ₃ m)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hdδ : d < δ) (hd1 : d ≤ 1) {A : Window} {D' D : Set ℂ} (hD' : IsOpen D')
    {Φ : (Ix → ℝ) → Cd}
    (hR : ∀ (o : Opening) (N : Nest), Seat V e τ (Seed.flow k 0 0).ρ o N →
      D' \ e.trace τ ⊆ phys (e.trace τ) o '' points N.inner.inside → ∀ (W : Window), points W = D \ e.trace τ →
      ∀ (B : Launch) (fi : ℂ → ℂ), B.valid N → o.model.matchesOn N k B → DifferentiableOn ℂ fi (points W) →
      MapsTo fi (points W) (points N.middle.inside) → (∀ z ∈ points W, phys (e.trace τ) o (fi z) = z) →
      ∀ᵐ w ∂paired k B.word, ccod (phys (e.trace τ) o) (e.η τ) D' (B.segment N w.1) =
        Φ (rd A W (pullAdd W fi (fun z => -tm (Seed.flow k 0 0) e τ o N (fi z)) (B.localField N k w.2))))
    (h1 : closure D' \ e.trace τ ⊆ (fun u => phys (e.trace τ) o (G u)) '' kcap a (d / 4)) (hη : e.η τ ∈ D')
    {W : Window} (hW : points W = D \ e.trace τ)
    (h2 : points W ⊆ (fun u => phys (e.trace τ) o (G u)) '' kcap (a + 1) (d / 3)) {Y Ob : Window}
    (hY : points Y = C.map '' H) (hYt : Y ≠ ⊤) (hOb : points Ob ⊆ H) (dC : DifferentiableOn ℂ C.map H)
    (iC : InjOn C.map H) (hL : Lift H C.map C.arg)
    (hsub : ∀ v ∈ closure (kcap (a + 3) (3 * d / 4)) ∩ H, v ∈ points Ob) {θ c₀ : ℝ}
    (hc : c₀ = -θ * chi k + m * period k) :
    ∀ᵐ w ∂paired k (farWord 1), ∀ y : Fld Y,
      coordField Ob C.map C.arg (chi k) y = restrictField Ob (mv hWin c₀ w.2) →
      cod (fun u => if u ≤ 0 then e.η τ else C.map (value (w.1.run u)) - z) 0 D' =
        Φ (rd A W (pullAdd W (fun v => v + z) (fun _ => θ * chi k) y)) := by
  have C' := S.fit.tip
  have n := self_nst C'.chart ha hd hdδ
  have hwo : (farWord 1).ordered := N2_4.ordered_one zero_le_one
  have hcl : Clear (farWord 1) d := (far_clear 1).mono hd1
  have hs := S.seat ha hd hdδ
  obtain ⟨fi, f1, f2, f3⟩ := S.back ha hd hdδ h2
  have hB : (lch (farWord 1) G k₀ δ ℓ₃).valid (inest G k₀ a d) :=
    n.launch_valid S.fit.logs.d3 S.fit.logs.e3 (Clear.ready hwo hd hcl)
  have hM : o.model.matchesOn (inest G k₀ a d) k (lch (farWord 1) G k₀ δ ℓ₃) :=
    n.launch_matches S.fit.logs.d3 S.fit.logs.e3 S.fit.logs.n3 hcl S.clear
      (fun u hu => S.small u (ball_subset_ball hdδ.le hu)) k
  have r1 := hR o _ hs (S.inner ha hd hdδ ((sdiff_subset_sdiff_left subset_closure).trans h1)) W hW _ fi hB hM f1 f2 f3
  have r2 := N27_3K11.line_code hk C' S.fit.logs ha hd hdδ hwo hcl hD' h1 (C'.tip_at S.hg S.hτ S.haw) hη
  have hχ : chi k ≠ 0 := (chi_pos hk).ne'
  filter_upwards [r1, r2] with w a1 ⟨s, hs0, hs1, hs2, a2⟩ y hy
  have hmap : ∀ v ∈ points W, v + z ∈ points Y := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := h2 hv
    rw [hY]
    refine ⟨u, hu.1, ?_⟩
    beta_reduce
    rw [S.fit.eq u hu.1]; simp
  -- the code of the line
  have e1 : cod (fun u => if u ≤ 0 then e.η τ else C.map (value (w.1.run u)) - z) 0 D' =
      cod (fun u => if u ≤ 0 then e.η τ else phys (e.trace τ) o (G (value (w.1.run u)))) 0 D' := by
    refine (cod_congr (S := s) hs0.1.le (fun t ht => ?_) ?_).symm
    · by_cases h3 : t ≤ 0
      · simp only [h3, ite_true]
      · simp only [h3, ite_false]
        rw [S.fit.eq _ (hs1 t ⟨not_le.1 h3, ht.2⟩)]; simp
    · simp only [not_le.2 hs0.1, ite_false]
      exact fun h => hs2 (subset_closure h)
  rw [e1, ← a2, a1]
  -- the field
  have hp := S.push hk ha hd hdδ (farWord 1) hYt hOb dC iC (fun u hu => by rw [hY]; exact ⟨u, hu, rfl⟩) hL
    (by simpa using hsub) (θ := θ) (α := -c₀ / chi k) (by rw [← hc]; field_simp) hy
  have h0 : MapsTo (fun w : ℂ => w + 0) (points hWin) (points hWin) := fun w hw => show w + 0 ∈ _ by rwa [add_zero]
  have e2 : pullAdd hWin (fun y => y + ((0 : ℝ) : ℂ)) (fun _ => -c₀ / chi k * chi k) (mv hWin c₀ w.2) = w.2 := by
    rw [Complex.ofReal_zero]
    unfold mv
    rw [N4_6FieldCompose.pullAdd_comp (by fun_prop) (add_left_injective _).injOn h0 continuousOn_const
      (by fun_prop) (add_left_injective _).injOn h0 continuousOn_const]
    refine Eq.trans (N4_6FieldRead.pullAdd_congr_on (g := fun z => z) (b := fun _ => 0) _ (fun u _ => ?_) fun u _ => ?_)
      ((pullAdd_self le_rfl w.2).trans (N28_2Fin.restrict_self w.2))
    · show u + 0 + 0 = u
      rw [add_zero, add_zero]
    · show c₀ + -c₀ / chi k * chi k = 0
      field_simp; ring
  rw [e2] at hp
  rw [hp]
  obtain ⟨hdm, him⟩ := hs.conf S.hg S.hτ
  have hWY : W ≤ around Y z := fun v hv => N25_1Fin.mem_around.2 (hmap v hv)
  have hmm : MapsTo (phys (e.trace τ) o) (points (inest G k₀ a d).middle.inside) (points (around Y z)) := by
    intro q hq
    obtain ⟨v, -, h1, h2, -⟩ := n.outer_points (n.mid_sub hq)
    refine N25_1Fin.mem_around.2 ?_
    rw [hY, h2, S.fit.eq v h1]
    exact ⟨v, h1, by simp⟩
  rw [pull_back hWY hdm him hmm (hs.tm_cont (good_flow hk) rfl S.hg S.hτ) f1 f2 f3]
  congr 2
  have hWY' : W ≤ around Y z := hWY
  unfold moveField
  rw [← pullAdd_self hWY', N4_6FieldCompose.pullAdd_comp (g := fun z => z) (by fun_prop)
    (add_left_injective _).injOn (fun w hw => N25_1Fin.mem_around.1 hw) continuousOn_const
    differentiableOn_id (injOn_id _) (fun u hu => hWY hu) continuousOn_const]
  exact N4_6FieldRead.pullAdd_congr_on _ (fun u _ => rfl) fun u _ => add_zero _

end IGBlueprint.Lib.N27_3K7
