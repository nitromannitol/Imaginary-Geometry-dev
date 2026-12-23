import IGBlueprint.Lib.N29_12FinRuleC
import IGBlueprint.Lib.N29_12FinOne

/-!
# Node 29.12: crossings in a good plane conic field

`Pln`: a conic field for which the lines are ordered by height and the contact rule with the flow
paths holds; almost every field is such (`ae_pln`). `pln_count`: a flow path crosses the conic ray
at most `⌈period / r⌉` times. `pln_self`: a crossing of a flow path with itself is between two
lifts of index `i ≠ 0`, `|i| r < period`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin

variable {p : Seed} {Φ : WPField p.r → PlaneRay} {S : ℝ → PlaneField → Ray}
  {F : WPField (sd p.q).r → PlaneRay}

/-- The heights which are used. -/
def Hts (p : Seed) (t₀ v : ℝ) : Set ℝ :=
  {t | ∃ n i : ℤ, t = t₀ + i * p.r ∨ t = v + i * p.r + n * period p.q}

theorem hts_countable (p : Seed) (t₀ v : ℝ) : (Hts p t₀ v).Countable := by
  have h1 : (range fun i : ℤ => t₀ + i * p.r).Countable := countable_range _
  have h2 : (range fun x : ℤ × ℤ => v + x.2 * p.r + x.1 * period p.q).Countable := countable_range _
  refine (h1.union h2).mono ?_
  rintro t ⟨n, i, rfl | rfl⟩
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨(n, i), rfl⟩

theorem hts_add {t₀ v t : ℝ} (ht : t ∈ Hts p t₀ v) (n : ℤ) : t + n * p.r ∈ Hts p t₀ v := by
  obtain ⟨m, i, rfl | rfl⟩ := ht
  · exact ⟨0, i + n, Or.inl (by push_cast; ring)⟩
  · exact ⟨m, i + n, Or.inr (by push_cast; ring)⟩

/-- A good conic field. -/
structure Pln (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay)
    (φ : ℝ) (w : ℂ) (Φ : WPField p.r → PlaneRay) (S : ℝ → PlaneField → Ray) (θ : ℝ)
    (H : PlaneField) : Prop where
  grid : Grid p.r (Hts p (θ * p.σ) (φ * p.σ)) (pl p S H)
  rule : ∀ t ∈ Hts p (θ * p.σ) (φ * p.σ), ∀ j : ℤ,
    Rule hk hG F (φ + j * p.r / p.σ) w S H (ang p t) (idx p t)
  path : ex (pl p S H (θ * p.σ)) = pos (con Φ θ H) 0
  nice : Nice (con Φ θ H)

theorem ae_pln (h273 : Frozen27_3) (h27 : N28_4Fin.Frozen27_5) (h28 : Frozen28_2)
    (h29 : N29_11Fin.Frozen29_2)
    (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (hF : PlaneVersion (sd p.q) F)
    (hΦ : PlaneVersion p Φ) (hS : ∀ α, Smp p Φ α (S α)) (φ θ : ℝ) (w : ℂ) :
    ∀ᵐ H ∂plaw p, Pln hk hG F φ w Φ S θ H := by
  have hT := hts_countable p (θ * p.σ) (φ * p.σ)
  have h1 : ∀ᵐ H ∂plaw p, ∀ t ∈ Hts p (θ * p.σ) (φ * p.σ), ∀ j : ℤ,
      Rule hk hG F (φ + j * p.r / p.σ) w S H (ang p t) (idx p t) :=
    (ae_ball_iff hT).2 fun t _ => ae_all_iff.2 fun j => ae_rule h273 h27 h28 hp hk hG hF hΦ hS _ w _ _
  filter_upwards [h1, ae_grid h29 hp hk.2 hΦ hS hT fun t ht n => hts_add ht n,
    ae_con hp hk.2 hΦ θ, ae_con hp hk.2 hΦ (ang p (θ * p.σ)), (hS (ang p (θ * p.σ))).seq]
    with H a1 a2 a3 a4 a5
  exact ⟨a2, a1, by rw [ex_pl a4 a5, con_ang hp hk.2], a3⟩

variable {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {φ θ : ℝ} {w : ℂ} {H : PlaneField}

theorem Pln.con (hp : p.good) (h : Pln hk hG F φ w Φ S θ H) {j : ℤ} {b : ℝ → ℂ}
    (hb : ∀ s, Fl hk hG F (φ + j * p.r / p.σ) w p H b s) :
    ∀ t ∈ Hts p (θ * p.σ) (φ * p.σ), ∀ s u, pl p S H t s = b u →
      Con p.q (t - (φ * p.σ + j * p.r)) (ex (pl p S H t)) (ex b) s u := by
  intro t ht s u hsu
  have h1 := h.rule t ht j b u (hb u) s hsu
  have hσ := (σ_pos hp hk.2).ne'
  have e : ang p t * p.σ + idx p t * p.r - (φ + j * p.r / p.σ) * p.σ =
      t - (φ * p.σ + j * p.r) := by
    rw [ang_idx hp hk.2]; field_simp
  rwa [e] at h1

theorem period_pos' (hk : flowing p.q) : 0 < period p.q := by
  have := chi_pos' hk
  unfold period
  positivity

theorem mem_hts (t₀ v : ℝ) (j n : ℤ) : v + j * p.r + n * period p.q ∈ Hts p t₀ v :=
  ⟨n, j, Or.inr rfl⟩

theorem mem_hts₀ (t₀ v : ℝ) : t₀ ∈ Hts p t₀ v := ⟨0, 0, Or.inl (by simp)⟩

/-- **The crossings of a flow path with the conic ray.** -/
theorem pln_count (hp : p.good) (h : Pln hk hG F φ w Φ S θ H) {j : ℤ} {b : ℝ → ℂ}
    (hc : Continuous b) (hb : ∀ s, Fl hk hG F (φ + j * p.r / p.σ) w p H b s) :
    {q : ℝ × ℝ | XP (pos (con Φ θ H) 0) (ex b) q.1 q.2}.encard ≤ (⌈period p.q / p.r⌉₊ : ℕ∞) := by
  rw [← h.path]
  exact strip_count h.grid (period_pos' hk) (fun n => mem_hts _ _ j n) hc (fun t => (hb t).locArc)
    (h.con hp hb) (mem_hts₀ _ _)

/-- Flow paths of one angle do not cross at a common logarithm. -/
theorem no_xp_of_fl {U : Window} {h : Fld U} {a b : ℝ → ℂ} {s t : ℝ} (ha : Fl hk hG F φ w p h a s)
    (hb : Fl hk hG F φ w p h b t) (he : a s = b t) : ¬ XP (ex a) (ex b) s t := by
  intro hx
  obtain ⟨L, g, -, -, -, hL, hg, hf, hxL, hlog, -, -, -⟩ := id ha
  obtain ⟨i, v, v', -, -, h1, -⟩ := ha.chart hL hg hf hxL hlog one_pos
  rw [he] at hxL hlog
  obtain ⟨j, q, q', -, -, h2, -⟩ := hb.chart hL hg hf hxL hlog one_pos
  obtain ⟨h0, e, f, hf1, hf2⟩ := XP.germ h1 h2 hx
  have n1 := (hg.rd (i + 1)).nice
  have n2 := (hg.rd (j + 1)).nice
  set A := Passage.fromRay ⊤ (rs i) ((ray F φ (rs i) g).addIndex 0).sequence (sd p.q) φ 0 with hA
  set B := Passage.fromRay ⊤ (rs j) ((ray F φ (rs j) g).addIndex 0).sequence (sd p.q) φ 0 with hB
  have eA : A.pos = ln F φ (rs i) g := funext n1.pos_eq
  have eB : B.pos = ln F φ (rs j) g := funext n2.pos_eq
  have hemp : A.crossPairs B = ∅ := cross_empty fun s t hst => by
    rw [eA, eB] at hst ⊢
    exact hg.cr (i + 1) (j + 1) s t hst
  have iA : A.I = univ := n1.dom
  have iB : B.I = univ := n2.dom
  have hmem : (v, q) ∈ A.crossPairs B := by
    refine ⟨e, ⟨n1.isPath.arc v ?_, n2.isPath.arc q ?_, ?_⟩, f, ?_, ?_⟩
    · show v ∈ A.I
      rw [iA]; trivial
    · show q ∈ B.I
      rw [iB]; trivial
    · show A.pos v = B.pos q
      rw [eA, eB]; exact h0
    · have : f.straight (pass A.pos) v := by rw [eA]; exact hf1
      exact this
    · have : f.switched e (pass B.pos) q := by rw [eB]; exact hf2
      exact this
  rw [hemp] at hmem
  exact hmem

/-- **The crossings of a flow path with itself.** -/
theorem pln_self (hp : p.good) (h : Pln hk hG F φ w Φ S θ H) {j : ℤ} {b : ℝ → ℂ}
    (hc : Continuous b) (hb : ∀ s, Fl hk hG F (φ + j * p.r / p.σ) w p H b s) {s u : ℝ}
    (hx : XP (ex b) (ex b) s u) :
    ∃ i : ℤ, i ≠ 0 ∧ b s = deck i (b u) ∧ |(i : ℝ)| * p.r < period p.q := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hx.1
  have hd : b s = deck n (b u) := by
    rw [hn]; unfold deck fullTurn; push_cast; ring
  refine ⟨n, fun h0 => ?_, hd, not_le.1 fun hle => ?_⟩
  · refine no_xp_of_fl (hb s) (hb u) ?_ hx
    rw [hn, h0]; simp
  · exact strip_self h.grid (period_pos' hk) (fun n => mem_hts _ _ j n) hc
      (fun t => (hb t).locArc) (h.con hp hb) hle hd hx

end IGBlueprint.Lib.N29_12Fin
