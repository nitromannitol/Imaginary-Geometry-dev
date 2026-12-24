import IGBlueprint.Lib.PrintedP5Start
import IGBlueprint.Lib.PrintedP5Duo

/-!
# IG IV, Theorem 1.7: two flow lines of one field

Two lines of the same field, from any two starts and with any two heights. In logarithmic time they are
`lg a₁` and `lg a₂`. `ae_two_lines`: almost surely, for the whole lines,

* `Duo`: every contact obeys the contact rule. The difference of heights at a contact depends only on the winding
  between the two logarithms.
* `Mate`: common arcs can be followed in both directions, and the lines never run against each other. With the next two
  points this is what `Mate.pairRule` asks for.
* Up to any two given times the two lines cross finitely often.
* `CutAt`: for any two last times there are smaller ones before which no line runs along its own past and the two lines
  have no common arc in the same direction, and the shorter lines still show all that the longer ones show.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N29_13Fin
open IGBlueprint.Lib.N37_1Fin (angUp gUp up)

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)}
  {β φ φ₁ φ₂ v v₁ v₂ : ℝ} {w w₁ w₂ u u₁ u₂ : ℂ} {U : Window} {h : Fld U} {g : PlaneField} {b : Background}
  {x y : ℝ → ℂ} {s t : ℝ}

/-! ### Two families of rays in one plane field -/

/-- A plane field which is good for two angles and two starts: contact rule, at most one crossing of any two rays, and
no ray passes through the start of the other line. -/
structure Twin (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay)
    (β φ : ℝ) (w₁ w₂ : ℂ) (g : PlaneField) : Prop where
  fst : Gd hk hG F β w₁ g
  snd : Gd hk hG F φ w₂ g
  rule : ∀ i j s t, ln F β (rs i) g s = ln F φ (rs j) g t →
    Con p.q ((β - φ) * chi p.q) (ln F β (rs i) g) (ln F φ (rs j) g) s t
  few : ∀ i j, {q : ℝ × ℝ | XP (ln F β (rs i) g) (ln F φ (rs j) g) q.1 q.2}.Subsingleton
  miss₁ : ∀ i s, ln F β (rs i) g s ≠ w₂
  miss₂ : ∀ j t, ln F φ (rs j) g t ≠ w₁

/-- A ray does not return to its start. -/
theorem ln_ne_start {z : ℂ} (hn : Nice (ray F φ z g)) (s : ℝ) : ln F φ z g s ≠ z := fun hs =>
  N27_1.ForcePersist.eta_ne_zero_of_ordinary (hn.ord s) le_rfl (add_eq_right.1 hs)

theorem ae_miss (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (hF : PlaneVersion (sd p.q) F) (φ : ℝ) (w : ℂ) :
    ∀ᵐ g ∂plaw (sd p.q), ∀ i s, ln F φ (rs i) g s ≠ w := by
  refine ae_all_iff.2 fun i => ?_
  by_cases hi : rs i = w
  · filter_upwards [ae_gd frozen27_3 frozen27_5 N28_2Proof.n28_2 hk hG hF φ w] with g hg s
    rw [← hi]
    exact ln_ne_start (hg.rd (i + 1)).nice s
  · exact ae_ne hk hF φ hi

theorem ae_twin (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (hF : PlaneVersion (sd p.q) F) (β φ : ℝ)
    (w₁ w₂ : ℂ) : ∀ᵐ g ∂plaw (sd p.q), Twin hk hG F β φ w₁ w₂ g := by
  have h28 : Frozen28_2 := N28_2Proof.n28_2
  have h29 : N29_11Fin.Frozen29_2 := N29_2Closed.n29_2_of @frozen27_5 h28
  filter_upwards [ae_two frozen27_3 frozen27_5 h28 hk hG hF β φ w₁,
    ae_gd frozen27_3 frozen27_5 h28 hk hG hF φ w₂, ae_miss hk hG hF β w₂, ae_miss hk hG hF φ w₁,
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_few frozen27_5 h28 h29 hk hF β φ (rs i) (rs j)]
    with g h1 h2 h3 h4 h5
  exact ⟨h1.fst, h2, h1.rule, h5, h3, h4⟩

/-- Near two germs of paths which cross at most once there is at most one crossing. -/
theorem local_few {X Y X' Y' : ℝ → ℂ} {s' t' : ℝ} (hx : Germ X X' s s') (hy : Germ Y Y' t t')
    (h : {q : ℝ × ℝ | XP X' Y' q.1 q.2}.Subsingleton) :
    ∃ N ∈ 𝓝 (s, t), (N ∩ {q | XP X Y q.1 q.2}).Finite := by
  obtain ⟨ε, hε, σ, -, hσ⟩ := hx
  obtain ⟨δ, hδ, τ, -, hτ⟩ := hy
  refine ⟨Ioo (s - ε) (s + ε) ×ˢ Ioo (t - δ) (t + δ),
    prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) (Ioo_mem_nhds (by linarith) (by linarith)),
    Set.Subsingleton.finite ?_⟩
  rintro ⟨a, c⟩ ⟨⟨ha, hc⟩, hq⟩ ⟨a', c'⟩ ⟨⟨ha', hc'⟩, hq'⟩
  dsimp only [mem_setOf_eq] at ha hc hq ha' hc' hq'
  have h1 := @h (_, _) (hq.germ (germ_of_fol hσ ha) (germ_of_fol hτ hc)) (_, _)
    (hq'.germ (germ_of_fol hσ ha') (germ_of_fol hτ hc'))
  have h2 := hσ.mono.injOn (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self ha') (congrArg Prod.fst h1)
  have h3 := hτ.mono.injOn (Ioo_subset_Icc_self hc) (Ioo_subset_Icc_self hc') (congrArg Prod.snd h1)
  exact Prod.ext h2 h3

/-- Two flow paths at a common logarithm, read in one plane field. -/
theorem read_twin (hT : ∀ L : Lab, L.ok U → ∃ g, Twin hk hG F β φ w₁ w₂ g ∧ Fits p.q p h L g)
    (hx : Fl hk hG F β w₁ p h x s) (hy : Fl hk hG F φ w₂ p h y t) (he : x s = y t) :
    ∃ g i j s' t', Twin hk hG F β φ w₁ w₂ g ∧ Germ (ex x) (ln F β (rs i) g) s s' ∧
      Germ (ex y) (ln F φ (rs j) g) t t' := by
  obtain ⟨L, -, -, -, -, hL, -, -, hxL, hlog, -, -, -⟩ := id hx
  obtain ⟨g, hg, hf⟩ := hT L hL
  obtain ⟨i, s', -, -, -, h1, -⟩ := hx.chart hL hg.fst hf hxL hlog one_pos
  rw [he] at hxL hlog
  obtain ⟨j, t', -, -, -, h2, -⟩ := hy.chart hL hg.snd hf hxL hlog one_pos
  exact ⟨g, i, j, s', t', hg, h1, h2⟩

/-- A flow path does not pass through the start of the other line. -/
theorem miss_of_twin (hT : ∀ L : Lab, L.ok U → ∃ g, Twin hk hG F β φ w₁ w₂ g ∧ Fits p.q p h L g)
    (hx : Fl hk hG F β w₁ p h x s) : ex x s ≠ w₂ := by
  obtain ⟨L, -, -, -, -, hL, -, -, hxL, hlog, -, -, -⟩ := id hx
  obtain ⟨g, hg, hf⟩ := hT L hL
  obtain ⟨i, s', -, -, -, h1, -⟩ := hx.chart hL hg.fst hf hxL hlog one_pos
  exact fun hs => hg.miss₁ i s' (h1.pos.trans hs)

/-- The translate of a flow path by a full turn is a flow path of another angle. -/
theorem fl_deck (hx : Fl hk hG F φ w p h x t) (i : ℤ) : Fl hk hG F (angUp p φ i) w p h (deck i ∘ x) t := by
  obtain ⟨L, g, j, s, s', hL, hg, hf, hxL, hlog, -, -, hgm⟩ := hx
  have e : Complex.exp ((deck i ∘ x) t) = Complex.exp (x t) := N29_1.exp_deck _ _
  refine N37_1Fin.fl_up hL hg hf i (i := j + 1) (t := s) ?_ (by rw [e]; exact hxL) ?_
  · rw [ex_deck]; exact hgm
  · rw [e, hlog]; exact (deck_turn i _).symm

/-- Good plane fields for a line and all translates of the other line. -/
def Twins (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ₁ φ₂ : ℝ)
    (w₁ w₂ : ℂ) (h : Fld U) : Prop :=
  ∀ i : ℤ, ∀ L : Lab, L.ok U → ∃ g, Twin hk hG F φ₁ (angUp p φ₂ i) w₁ w₂ g ∧ Fits p.q p h L g

/-- **The contact rule for two lines.** -/
theorem duo_of_twins (hT : Twins hk hG F φ₁ φ₂ w₁ w₂ h) (hx : ∀ s, Fl hk hG F φ₁ w₁ p h x s)
    (hy : ∀ t, Fl hk hG F φ₂ w₂ p h y t) : Duo p.q x y := fun i =>
  ⟨(φ₁ - angUp p φ₂ i) * chi p.q, fun s r hsr => by
    obtain ⟨g, a, c, s', t', hg, h1, h2⟩ := read_twin (hT i) (hx s) (fl_deck (hy r) i) hsr
    rw [ex_deck] at h2
    refine Con.germ h1 h2 (hg.rule a c s' t' ?_)
    rw [h1.pos, h2.pos]
    show Complex.exp (x s) = Complex.exp (y r)
    rw [hsr, N29_1.exp_deck]⟩

/-- Two points with the same exponential differ by full turns. -/
theorem eq_deck_of_exp {a c : ℂ} (he : Complex.exp a = Complex.exp c) : ∃ i : ℤ, a = deck i c := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  refine ⟨n, ?_⟩
  rw [deck_turn, hn]
  unfold N31_6Fin.turn fullTurn
  push_cast; ring

/-- Near every contact there are finitely many crossings. -/
theorem local_of_twins (hT : Twins hk hG F φ₁ φ₂ w₁ w₂ h) (hx : ∀ s, Fl hk hG F φ₁ w₁ p h x s)
    (hy : ∀ t, Fl hk hG F φ₂ w₂ p h y t) (s t : ℝ) (he : ex x s = ex y t) :
    ∃ N ∈ 𝓝 (s, t), (N ∩ {q | XP (ex x) (ex y) q.1 q.2}).Finite := by
  obtain ⟨i, hi⟩ := eq_deck_of_exp he
  obtain ⟨g, a, c, s', t', hg, h1, h2⟩ := read_twin (hT i) (hx s) (fl_deck (hy t) i) hi
  rw [ex_deck] at h2
  exact local_few h1 h2 (hg.few a c)

/-! ### Two lines from starts with the same exponential -/

include hk in
theorem gr_shift (hg : Gr F φ w g) (c : ℝ) : Gr F (φ + c / (sd p.q).σ) w (shift g (-c)) := by
  intro i q ρ hρ d hz
  have h1 := hg i q ρ hρ hz
  rw [ray_shift hk, nf_shift hk]
  exact h1

/-- **Near its start the line is a given ordinary ray**, on a given sheet of a given disk. -/
theorem start_at (hv : φ * (sd p.q).σ = v) {a : OffRay} (ha : a.continuation p u v h) {q : ℚ × ℚ} {ρ : ℚ}
    (hd : (⟨ratC q, ρ⟩ : TravelDisk).allowed U) (hρ : 0 < (ρ : ℝ)) (hok : ∀ N, (cl q ρ N).ok U)
    (hx : Complex.exp u ∈ points (TravelDisk.inside ⟨ratC q, ρ⟩)) {N : ℤ}
    (hlog : (cl q ρ N).sh.log (Complex.exp u) = u) (hg : Gd hk hG F φ (Complex.exp u) g)
    (hgr : Gr F φ (Complex.exp u) g) (hfit : Fits p.q p h (cl q ρ N) g) :
    ∃ (T t : ℝ) (ς : ℝ → ℝ), 0 < t ∧ ς 0 = 0 ∧
      Fol a.pos (ini (Complex.exp u) (ln F φ (Complex.exp u) g) T) 0 t ς := by
  obtain ⟨hmax, h2, -⟩ := ha
  have h0 : (0 : ℂ) ∉ Metric.ball (ratC q) (2 * (ρ : ℝ)) := by
    have := (hok 0).notMem
    simpa [cl] using this
  have hl : (discSheet 0 (ratC q) N).over (TravelDisk.collar ⟨ratC q, ρ⟩) :=
    discSheet_over (by linarith) h0 N
  obtain ⟨t, ht, hf⟩ := h2 _ hd hx (discSheet 0 (ratC q) N) rfl hl hlog
  have hn : Nice (ray F φ (Complex.exp u) g) := (hg.rd 0).nice
  have hR := hn.ridge (Complex.exp u)
  have h3 := (read_eq hk hv hρ hfit hgr (i := 0) hx fun _ _ => rfl).trans (exit_arc hn _ _)
  have h4 : arc a.pos 0 t = arc (ini (Complex.exp u) (pos (ray F φ (Complex.exp u) g) (Complex.exp u))
      ((ray F φ (Complex.exp u) g).exitTime
        (around (TravelDisk.inside ⟨ratC q, ρ⟩) (Complex.exp u)))) 0 1 := hf.trans h3
  obtain ⟨ς, e1, -, hς⟩ := fol_of_arcs ht zero_lt_one
    (Complex.continuous_exp.comp hmax.1).continuousOn
    (fun r hr => locArc_of (hmax.2.2.2.1 r hr.1)) (ini_continuous hR _).continuousOn
    (fun r hr => ini_arc hR hr.1) h4
  exact ⟨_, t, ς, ht, e1, hς⟩

/-- The line in logarithmic time. -/
def lg (a : OffRay) : ℝ → ℂ := a.u ∘ Real.exp

/-- A line which starts as the ray `X`, in logarithmic time. -/
theorem germ_start {a : OffRay} {X : ℝ → ℂ} {T : ℝ} {ς : ℝ → ℝ} (h0 : ς 0 = 0)
    (hς : Fol a.pos (ini w X T) 0 t ς) {r : ℝ} (hr : Real.exp r < t) :
    Germ (ex (lg a)) X r (T + Real.log (ς (Real.exp r))) ∧ 0 < ς (Real.exp r) := by
  have h1 : Real.exp r ∈ Ioo 0 t := ⟨Real.exp_pos _, hr⟩
  have h2 : 0 < ς (Real.exp r) := by
    rw [← h0]
    exact hς.mono ⟨le_rfl, h1.1.le.trans h1.2.le⟩ (Ioo_subset_Icc_self h1) h1.1
  have h3 : Germ (ex (lg a)) a.pos r (Real.exp r) :=
    ⟨1, one_pos, Real.exp, rfl, Real.continuous_exp.continuousOn, Real.exp_strictMono.strictMonoOn _,
      fun _ _ => rfl⟩
  exact ⟨(h3.trans (germ_of_fol hς h1)).trans (germ_ini h2), h2⟩

/-- **Near a common start two lines cross at most once.** -/
theorem corner_of_eq (hv₁ : φ₁ * (sd p.q).σ = v₁) (hv₂ : φ₂ * (sd p.q).σ = v₂) {a₁ a₂ : OffRay}
    (h₁ : a₁.continuation p u₁ v₁ h) (h₂ : a₂.continuation p u₂ v₂ h) (hu : Complex.exp u₁ ∈ points U)
    (he : Complex.exp u₂ = Complex.exp u₁)
    (hh : ∀ n : ℤ, ∀ L : Lab, L.ok U → ∃ g, ((Gd hk hG F φ₁ (Complex.exp u₁) g ∧ Gr F φ₁ (Complex.exp u₁) g) ∧
      (Gd hk hG F (angUp p φ₂ n) (Complex.exp u₁) g ∧ Gr F (angUp p φ₂ n) (Complex.exp u₁) g) ∧
      {q : ℝ × ℝ | XP (ln F φ₁ (Complex.exp u₁) g) (ln F (angUp p φ₂ n) (Complex.exp u₁) g) q.1 q.2}.Subsingleton) ∧
      Fits p.q p h L g) :
    ∃ M, {q : ℝ × ℝ | q.1 ≤ M ∧ q.2 ≤ M ∧ XP (ex (lg a₁)) (ex (lg a₂)) q.1 q.2}.Finite := by
  obtain ⟨n, hn⟩ := eq_deck_of_exp he
  obtain ⟨d, l, hd, hx, hz, hl, hlog, -⟩ := exists_travel hu rfl
  obtain ⟨q, ρ, rfl, hρ, hok⟩ := allowed_cases hd
  have h0 : (0 : ℂ) ∉ Metric.ball (ratC q) (2 * (ρ : ℝ)) := by
    have := (hok 0).notMem
    simpa [cl] using this
  obtain ⟨N, hN⟩ := exists_label (q := ratC q) (ρ := 2 * (ρ : ℝ)) (by linarith) h0 hz hl
  have hlog₁ : (cl q ρ N).sh.log (Complex.exp u₁) = u₁ :=
    (hN (inside_sub_collar ⟨ratC q, ρ⟩ hρ (subset_closure hx))).symm.trans hlog
  obtain ⟨g, ⟨⟨g1, r1⟩, ⟨g2, r2⟩, hfew⟩, hfit⟩ := hh (-n) _ (hok N)
  have hang : angUp p (angUp p φ₂ (-n)) n = φ₂ := by
    unfold N37_1Fin.angUp; push_cast; ring
  have g3 : Gd hk hG F φ₂ (Complex.exp u₂) (gUp p g n) := by
    have := N37_1Fin.gd_up (p := p) g2 n
    rwa [hang, ← he] at this
  have r3 : Gr F φ₂ (Complex.exp u₂) (gUp p g n) := by
    have : Gr F (angUp p (angUp p φ₂ (-n)) n) (Complex.exp u₁) (gUp p g n) := gr_shift (hk := hk) r2 _
    rwa [hang, ← he] at this
  have hlog₂ : (cl q ρ (N + n)).sh.log (Complex.exp u₂) = u₂ := by
    have := N37_1Fin.log_up (L := cl q ρ N) n (Complex.exp u₁)
    rw [hlog₁] at this
    rw [he, hn, deck_turn]
    exact this
  obtain ⟨T₁, t₁, ς₁, ht₁, e1, hς₁⟩ := start_at hv₁ h₁ hd hρ hok hx hlog₁ g1 r1 hfit
  obtain ⟨T₂, t₂, ς₂, ht₂, e2, hς₂⟩ := start_at hv₂ h₂ hd hρ hok (by rw [he]; exact hx) hlog₂ g3 r3
    (N37_1Fin.fits_up (hok N) hfit n)
  have hln : ln F φ₂ (Complex.exp u₂) (gUp p g n) = ln F (angUp p φ₂ (-n)) (Complex.exp u₁) g := by
    have := N37_1Fin.ln_up (p := p) (F := F) (φ := angUp p φ₂ (-n)) (g := g) hk n (Complex.exp u₁)
    rw [hang] at this
    rw [he]
    exact this
  rw [hln] at hς₂
  have hm : 0 < min t₁ t₂ := lt_min ht₁ ht₂
  have hM : ∀ r ≤ Real.log (min t₁ t₂) - 1, Real.exp r < min t₁ t₂ := fun r hr =>
    (Real.lt_log_iff_exp_lt hm).1 (by linarith)
  refine ⟨Real.log (min t₁ t₂) - 1, Set.Subsingleton.finite ?_⟩
  rintro ⟨r, r'⟩ ⟨hr, hr', hq⟩ ⟨k, k'⟩ ⟨hj, hj', hq'⟩
  dsimp only at hr hr' hj hj' hq hq'
  have m1 : ∀ r ≤ Real.log (min t₁ t₂) - 1, Real.exp r < t₁ := fun r hr => (hM r hr).trans_le (min_le_left _ _)
  have m2 : ∀ r ≤ Real.log (min t₁ t₂) - 1, Real.exp r < t₂ := fun r hr => (hM r hr).trans_le (min_le_right _ _)
  obtain ⟨a1, b1⟩ := germ_start e1 hς₁ (m1 r hr)
  obtain ⟨a2, b2⟩ := germ_start e2 hς₂ (m2 r' hr')
  obtain ⟨a3, b3⟩ := germ_start e1 hς₁ (m1 k hj)
  obtain ⟨a4, b4⟩ := germ_start e2 hς₂ (m2 k' hj')
  have h5 := @hfew (_, _) (hq.germ a1 a2) (_, _) (hq'.germ a3 a4)
  have inj : ∀ {T t : ℝ} {ς : ℝ → ℝ}, StrictMonoOn ς (Icc 0 t) → ∀ {r k : ℝ}, Real.exp r < t →
      Real.exp k < t → 0 < ς (Real.exp r) → 0 < ς (Real.exp k) →
      T + Real.log (ς (Real.exp r)) = T + Real.log (ς (Real.exp k)) → r = k := by
    intro T t ς hς r k h1 h2 h3 h4 h5
    exact Real.exp_injective (hς.injOn ⟨(Real.exp_pos r).le, h1.le⟩ ⟨(Real.exp_pos k).le, h2.le⟩
      (Real.log_injOn_pos h3 h4 (add_left_cancel h5)))
  exact Prod.ext (inj hς₁.mono (m1 r hr) (m1 k hj) b1 b3 (congrArg Prod.fst h5))
    (inj hς₂.mono (m2 r' hr') (m2 k' hj') b2 b4 (congrArg Prod.snd h5))

/-! ### The cut -/

/-- Common arcs which start before given times are seen on the paths before these times. -/
theorem co_congr {X X' Y Y' : ℝ → ℂ} {S T : ℝ} (hX : ∀ r < S, X r = X' r) (hY : ∀ r < T, Y r = Y' r)
    (hs : s < S) (ht : t < T) (h : Co X Y s t) : Co X' Y' s t := by
  obtain ⟨u, hu, σ, h0, hσ⟩ := h
  have hc : ContinuousWithinAt σ (Icc s u) s := hσ.cont s ⟨le_rfl, le_of_lt hu⟩
  have h1 : ∀ᶠ r in 𝓝[Icc s u] s, σ r < T := hc.eventually (Iio_mem_nhds (by rw [h0]; exact ht))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h1)
  have hu' : s < u := hu
  let r₀ := min u (min (s + ε / 2) ((s + S) / 2))
  have a1 : s < r₀ := lt_min hu' (lt_min (by linarith) (by linarith))
  have a2 : r₀ ≤ u := min_le_left _ _
  have a3 : r₀ ≤ s + ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have a4 : r₀ ≤ (s + S) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r₀, a1, σ, h0, hσ.cont.mono (Icc_subset_Icc le_rfl a2), hσ.mono.mono (Icc_subset_Icc le_rfl a2),
    fun r hr => ?_⟩
  have hr' : r ∈ Icc s u := ⟨hr.1, hr.2.trans a2⟩
  have h2 : σ r < T := hb (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]) hr'
  rw [← hY _ h2, hσ.pos r hr', hX r (by linarith [hr.2])]

/-- What is asked of a cut of two paths with starts `w₁`, `w₂` and last times `L`, `L'`. The parts that remain are `A`
and `B`, each empty or an initial piece of the time. -/
structure CutAt (X Y : ℝ → ℂ) (w₁ w₂ : ℂ) (L L' : ℝ) (A B : Set ℝ) : Prop where
  fst : A = ∅ ∨ ∃ S ≤ L, A = Iic S
  snd : B = ∅ ∨ ∃ T ≤ L', B = Iic T
  self₁ : ∀ S ∈ A, ∀ s r, s < r → r < S → ¬ Co X X s r
  self₂ : ∀ T ∈ B, ∀ s r, s < r → r < T → ¬ Co Y Y s r
  pair : ∀ S ∈ A, ∀ T ∈ B, ∀ s < S, ∀ t < T, ¬ Co X Y s t
  shown₁ : ∀ q ≤ L, X q = w₁ ∨ (∃ s ∈ A, X s = X q) ∨ ∃ t ∈ B, Y t = X q
  shown₂ : ∀ q ≤ L', Y q = w₂ ∨ (∃ s ∈ A, X s = Y q) ∨ ∃ t ∈ B, Y t = Y q

/-- The first retrace of a path which agrees with a path `z` with the contact rule. -/
theorem self_cut {k L : ℝ} {u₀ : ℂ} {z : ℝ → ℂ} (hz : Rul k u₀ z) (hzx : ∀ s ≤ L, z s = x s) :
    ∃ T ≤ L, (∀ s r, s < r → r < T → ¬ Co (ex x) (ex x) s r) ∧
      ∀ q ≤ L, ex x q = Complex.exp u₀ ∨ ∃ s ≤ T, ex x s = ex x q := by
  obtain ⟨T, hTL, h1, h2⟩ := hz.cut L
  have he : ∀ s ≤ L, ex z s = ex x s := fun s hs => congrArg Complex.exp (hzx s hs)
  refine ⟨T, hTL, fun s r hsr hr hco => h1 s r hsr hr ?_, fun q hq => ?_⟩
  · exact co_congr (fun r hr => (he r (hr.le.trans hTL)).symm) (fun r hr => (he r (hr.le.trans hTL)).symm)
      (hsr.trans hr) hr hco
  · rw [← he q hq]
    refine (h2 q hq).imp_right fun ⟨s, hs, e⟩ => ⟨s, hs, ?_⟩
    rw [← he s (hs.trans hTL), e]

/-- **The cut**, for two paths which are first cut at their own retraces. -/
theorem cutAt_of {X Y : ℝ → ℂ} (h : Mate X Y) {L L' Tx Ty : ℝ} (hTx : Tx ≤ L) (hTy : Ty ≤ L')
    (h1 : ∀ s r, s < r → r < Tx → ¬ Co X X s r) (h2 : ∀ q ≤ L, X q = w₁ ∨ ∃ s ≤ Tx, X s = X q)
    (h3 : ∀ s r, s < r → r < Ty → ¬ Co Y Y s r) (h4 : ∀ q ≤ L', Y q = w₂ ∨ ∃ s ≤ Ty, Y s = Y q) :
    ∃ A B, CutAt X Y w₁ w₂ L L' A B := by
  obtain ⟨A, B, hA, hB, h5, h6, h7⟩ := h.cut h1 h3
  have lA : ∀ S ∈ A, S ≤ Tx := by
    rcases hA with rfl | ⟨S, hS, rfl⟩
    · exact fun _ h => absurd h (notMem_empty _)
    · exact fun _ h => (mem_Iic.1 h).trans hS
  have lB : ∀ S ∈ B, S ≤ Ty := by
    rcases hB with rfl | ⟨S, hS, rfl⟩
    · exact fun _ h => absurd h (notMem_empty _)
    · exact fun _ h => (mem_Iic.1 h).trans hS
  refine ⟨A, B, hA.imp_right fun ⟨S, hS, e⟩ => ⟨S, hS.trans hTx, e⟩,
    hB.imp_right fun ⟨S, hS, e⟩ => ⟨S, hS.trans hTy, e⟩,
    fun S hS s r hsr hr => h1 s r hsr (hr.trans_le (lA S hS)),
    fun S hS s r hsr hr => h3 s r hsr (hr.trans_le (lB S hS)), h5, fun q hq => ?_, fun q hq => ?_⟩
  · refine (h2 q hq).imp_right fun ⟨r, hr, e⟩ => ?_
    rcases h6 r hr with h8 | ⟨t, ht, h8⟩
    · exact Or.inl ⟨r, h8, e⟩
    · exact Or.inr ⟨t, ht, h8.trans e⟩
  · refine (h4 q hq).imp_right fun ⟨r, hr, e⟩ => ?_
    rcases h7 r hr with h8 | ⟨t, ht, h8⟩
    · exact Or.inr ⟨r, h8, e⟩
    · exact Or.inl ⟨t, ht, h8.trans e⟩

/-! ### Almost surely -/

theorem lg_bot {a : OffRay} (hc : Continuous a.u) (h0 : ∀ t ≤ 0, a.u t = u) : Tendsto (lg a) atBot (𝓝 u) := by
  have := hc.tendsto 0
  rw [h0 0 le_rfl] at this
  exact this.comp Real.tendsto_exp_atBot

/-- The facts about two lines which come from one direction. -/
theorem ae_duo (hb : Bgd b p) (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    (hF : PlaneVersion (sd p.q) F) (hv₁ : φ₁ * (sd p.q).σ = v₁) (hv₂ : φ₂ * (sd p.q).σ = v₂)
    (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U) :
    ∀ᵐ h ∂b.law, Duo p.q (lg (offGraph b p u₁ v₁ h)) (lg (offGraph b p u₂ v₂ h)) ∧
      ∀ Tx Ty, {q : ℝ × ℝ | q.1 ≤ Tx ∧ q.2 ≤ Ty ∧
        XP (ex (lg (offGraph b p u₁ v₁ h))) (ex (lg (offGraph b p u₂ v₂ h))) q.1 q.2}.Finite := by
  have h28 : Frozen28_2 := N28_2Proof.n28_2
  have h29 : N29_11Fin.Frozen29_2 := N29_2Closed.n29_2_of @frozen27_5 h28
  have hgood : ∀ (φ : ℝ) (w : ℂ), ∀ᵐ g ∂plaw (sd p.q), Gd hk hG F φ w g ∧ Gr F φ w g := fun φ w =>
    (ae_gd frozen27_3 frozen27_5 h28 hk hG hF φ w).and (ae_gr hk hG hF φ w)
  have hT : ∀ᵐ h ∂b.law, Twins hk hG F φ₁ φ₂ (Complex.exp u₁) (Complex.exp u₂) h :=
    ae_all_iff.2 fun i => hb.lift hp hk (ae_twin hk hG hF _ _ _ _)
  have hC : ∀ᵐ h ∂b.law, ∀ n : ℤ, ∀ L : Lab, L.ok b.U → ∃ g,
      ((Gd hk hG F φ₁ (Complex.exp u₁) g ∧ Gr F φ₁ (Complex.exp u₁) g) ∧
      (Gd hk hG F (angUp p φ₂ n) (Complex.exp u₁) g ∧ Gr F (angUp p φ₂ n) (Complex.exp u₁) g) ∧
      {q : ℝ × ℝ | XP (ln F φ₁ (Complex.exp u₁) g) (ln F (angUp p φ₂ n) (Complex.exp u₁) g) q.1 q.2}.Subsingleton) ∧
      Fits p.q p h L g :=
    ae_all_iff.2 fun n => hb.lift hp hk ((hgood φ₁ _).and ((hgood _ _).and
      (ae_few frozen27_5 h28 h29 hk hF φ₁ (angUp p φ₂ n) (Complex.exp u₁) (Complex.exp u₁))))
  filter_upwards [(hb.offGraph hp hk v₁ hu₁).2, (hb.offGraph hp hk v₂ hu₂).2, hT, hC,
    hb.lift hp hk (hgood φ₁ (Complex.exp u₁)), hb.lift hp hk (hgood φ₂ (Complex.exp u₂))]
    with h h1 h2 hT hC hh₁ hh₂
  replace h1 := h1.1
  replace h2 := h2.1
  have hx : ∀ s, Fl hk hG F φ₁ (Complex.exp u₁) p h (lg (offGraph b p u₁ v₁ h)) s := fun s =>
    Fl.comp Real.continuous_exp Real.exp_strictMono (fl_of_cont hv₁ hh₁ h1 (Real.exp_pos s))
  have hy : ∀ s, Fl hk hG F φ₂ (Complex.exp u₂) p h (lg (offGraph b p u₂ v₂ h)) s := fun s =>
    Fl.comp Real.continuous_exp Real.exp_strictMono (fl_of_cont hv₂ hh₂ h2 (Real.exp_pos s))
  have cx : Continuous (lg (offGraph b p u₁ v₁ h)) := h1.1.1.comp Real.continuous_exp
  have cy : Continuous (lg (offGraph b p u₂ v₂ h)) := h2.1.1.comp Real.continuous_exp
  have bx := (Complex.continuous_exp.tendsto _).comp (lg_bot h1.1.1 h1.1.2.1)
  have by' := (Complex.continuous_exp.tendsto _).comp (lg_bot h2.1.1 h2.1.2.1)
  refine ⟨duo_of_twins hT hx hy, fun Tx Ty => finite_cross (Complex.continuous_exp.comp cx)
    (Complex.continuous_exp.comp cy) bx by' (fun s => miss_of_twin (hT 0) (hx s)) (fun t ht => ?_)
    (local_of_twins hT hx hy) ?_ Tx Ty⟩
  · obtain ⟨L, -, -, -, -, hL, -, -, hyL, hlog, -, -, -⟩ := id (fl_deck (hy t) 0)
    obtain ⟨g, hg, hf⟩ := hT 0 L hL
    obtain ⟨j, t', -, -, -, h3, -⟩ := (fl_deck (hy t) 0).chart hL hg.snd hf hyL hlog one_pos
    refine hg.miss₂ j t' (h3.pos.trans ?_)
    show Complex.exp (deck 0 _) = _
    rw [N29_1.exp_deck]
    exact ht
  · by_cases he : Complex.exp u₂ = Complex.exp u₁
    · exact corner_of_eq hv₁ hv₂ h1 h2 hu₁ he hC
    · obtain ⟨M, hM⟩ := corner_of_ne bx by' (Ne.symm he)
      refine ⟨M, (finite_empty (α := ℝ × ℝ)).subset fun q hq => ?_⟩
      exact absurd hq.2.2.1 (hM q.1 hq.1 q.2 hq.2.1)

/-- **A5 for two lines.** Almost surely the two whole lines have the contact rule in both directions, cross finitely
often up to any two times, and can be cut at any two times. -/
theorem ae_two_lines (hb : Bgd b p) (hp : p.good) (hk : flowing p.q) (v₁ v₂ : ℝ)
    (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U) :
    ∀ᵐ h ∂b.law, ∀ x y, x = lg (offGraph b p u₁ v₁ h) → y = lg (offGraph b p u₂ v₂ h) →
      (Duo p.q x y ∧ Duo p.q y x) ∧ (Mate (ex x) (ex y) ∧ ∀ s t, ¬ Co (ex x) (neg (ex y)) s (-t)) ∧
      (∀ Tx Ty, {q : ℝ × ℝ | q.1 ≤ Tx ∧ q.2 ≤ Ty ∧ XP (ex x) (ex y) q.1 q.2}.Finite) ∧
      (∀ Tx Ty, {q : ℝ × ℝ | q.1 ≤ Ty ∧ q.2 ≤ Tx ∧ XP (ex y) (ex x) q.1 q.2}.Finite) ∧
      ∀ L L', ∃ A B, CutAt (ex x) (ex y) (Complex.exp u₁) (Complex.exp u₂) L L' A B := by
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 frozen27_5 N28_2Proof.n28_2 hk
  have hσ : (sd p.q).σ ≠ 0 := N28_2Fin.σ_ne (good hk) hk.2
  have e₁ := div_mul_cancel₀ v₁ hσ
  have e₂ := div_mul_cancel₀ v₂ hσ
  filter_upwards [ae_duo hb hp hk hG hF e₁ e₂ hu₁ hu₂, ae_duo hb hp hk hG hF e₂ e₁ hu₂ hu₁,
    ae_line hb hp hk hG hF e₁ hu₁, ae_line hb hp hk hG hF e₂ hu₂] with h h1 h2 h3' h5' x y hx hy
  obtain ⟨h3, -, h4⟩ := h3'
  obtain ⟨h5, -, h6⟩ := h5'
  subst hx hy
  have cx : Continuous (lg (offGraph b p u₁ v₁ h)) := h3.1.1.comp Real.continuous_exp
  have cy : Continuous (lg (offGraph b p u₂ v₂ h)) := h5.1.1.comp Real.continuous_exp
  have arc : ∀ {a : OffRay}, (∀ t > 0, a.passage.localArc t) → ∀ s, LocArc (ex (lg a)) s := fun {a} ha s =>
    locArc_of_germ (y := a.pos) (t := Real.exp s)
      ⟨1, one_pos, Real.exp, rfl, Real.continuous_exp.continuousOn, Real.exp_strictMono.strictMonoOn _,
        fun _ _ => rfl⟩ (locArc_of (ha _ (Real.exp_pos s)))
  have hm := h1.1.mate cx cy (arc h3.1.2.2.2.1) (arc h5.1.2.2.2.1)
  refine ⟨⟨h1.1, h2.1⟩, ⟨hm, fun s t => h1.1.norev s t⟩, h1.2, fun Tx Ty => h2.2 Ty Tx, fun L L' => ?_⟩
  obtain ⟨z, hz, -, hzx⟩ := h4 (Real.exp L) (Real.exp_pos _)
  obtain ⟨z', hz', -, hzy⟩ := h6 (Real.exp L') (Real.exp_pos _)
  obtain ⟨Tx, a1, a2, a3⟩ := self_cut hz fun s hs => hzx s (Real.exp_le_exp.2 hs)
  obtain ⟨Ty, b1, b2, b3⟩ := self_cut hz' fun s hs => hzy s (Real.exp_le_exp.2 hs)
  exact cutAt_of hm a1 b1 a2 a3 b2 b3

end IGBlueprint.PrintedP5
