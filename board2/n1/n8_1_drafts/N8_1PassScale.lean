import IGBlueprint.Lib.N8_1StageAlign
import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N61_1C
import InteractingSLE.SLE8.TraceBridge
import InteractingSLE.Spec.Sec5.StagedRepLaterScale
import InteractingSLE.Spec.Restart.FlowStopIdentLLTerminal
import InteractingSLE.Spec.ZhanGT4.CrosscutRestart

/-!
# Node 8.1, Module 2a: Scaling, Canonical Terminal Normalization, and Discrete-Pattern Metric Space

Provides the deterministic geometric/analytic infrastructure for `N8_1PassLimit`:
1. `inv_tendsto_of_uniform`: on compact `K = closure half`, if `f_n → f` uniformly in `C(K, Sph)`,
   `f` is injective on `K`, and `f_n x_n → f x`, then `x_n → x`.
2. `align_path`, `align_zipChart`, `align_reword_pattern_and_tendsto`: exact Brownian-scaling
   behavior of `a.path`, `a.zipChart`, and `a.reword` under `Align ε a b` (including the 3-line
   threshold invariance `J_0 = I_0` forcing identical zero-mark patterns!).
3. `Wall.scale`, `scale_flip`, `passWord_scale`, `dilation_exchange_cancel`: exact positive
   dilation invariance of `Pass.downArc` under any rescaling `f_ret = A.retained.chart ∘ dilation a`.
4. `canonNorm` & `canonRem`: Borel-measurable 3-point-normalized terminal strip chart
   (`pt 0 ↦ pt 0`, `pole ↦ pole`, `realPt s.opp.sign ↦ realPt s.opp.sign`) and its described
   remaining wall, plus uniform continuity under `F_n → F` and `d → 1` via `inv_tendsto_of_uniform`.
5. `SigmaState`: Polish metric space `Σ i : ι, X i` over a finite index type `ι` with discrete
   pattern coordinates (`MetricSpace`, `PolishSpace`, `BorelSpace`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1PassScale

open IGBlueprint InteractingSLE IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N8_1StageAlign

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

/-! ### 1. Compact-space uniform-limit inverse convergence -/

/-- On a compact metric space `K`, if `f_n → f` in `C(K, Sph)` (uniformly on `K`), `x₀` is the
UNIQUE preimage of `f₀ x₀` in `K`, and `f_n (x_n) → f₀ x₀`, then `x_n → x₀`! -/
theorem inv_tendsto_of_uniform {K : Type} [MetricSpace K] [CompactSpace K]
    {f : ℕ → C(K, Sph)} {f₀ : C(K, Sph)}
    (hf : Tendsto f atTop (𝓝 f₀)) {x : ℕ → K} {x₀ : K}
    (huniq : ∀ y : K, f₀ y = f₀ x₀ → y = x₀)
    (hfx : Tendsto (fun n => f n (x n)) atTop (𝓝 (f₀ x₀))) :
    Tendsto x atTop (𝓝 x₀) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push_neg at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  -- Extract a strictly increasing subsequence `φ : ℕ → ℕ` with `dist (x (φ n)) x₀ ≥ ε`!
  have hsub : ∀ N : ℕ, ∃ n ≥ N, ε ≤ dist (x n) x₀ := hfreq
  choose next hnext_ge hnext_dist using hsub
  let φ : ℕ → ℕ := fun n => Nat.rec (next 0) (fun _ prev => next (prev + 1)) n
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n =>
    lt_of_lt_of_le (Nat.lt_succ_self (φ n)) (hnext_ge (φ n + 1))
  have hφ_dist : ∀ n, ε ≤ dist (x (φ n)) x₀ := fun n => by
    cases n with
    | zero => exact hnext_dist 0
    | succ m => exact hnext_dist (φ m + 1)
  -- By compactness of `K`, `x ∘ φ` has a convergent subsequence `x (φ (ψ n)) → x₁`!
  obtain ⟨x₁, -, ψ, hψ_strict, hψ_tend⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (x (φ n)))
  have hφψ_tend : Tendsto (φ ∘ ψ) atTop atTop := (hφ_strict.comp hψ_strict).tendsto_atTop
  -- Uniform convergence `f (φ (ψ n)) → f₀` + continuity of `f₀` gives `f (φ (ψ n)) (x (φ (ψ n))) → f₀ x₁`!
  have hlim1 : Tendsto (fun n => f (φ (ψ n)) (x (φ (ψ n)))) atTop (𝓝 (f₀ x₁)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hf_u := (Metric.tendsto_atTop.1 (hf.comp hφψ_tend)) (δ / 2) (half_pos hδ)
    have hf0_c := (Metric.tendsto_atTop.1 ((f₀.continuous.tendsto x₁).comp hψ_tend)) (δ / 2) (half_pos hδ)
    obtain ⟨N₁, hN₁⟩ := hf_u
    obtain ⟨N₂, hN₂⟩ := hf0_c
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have h1 : dist (f (φ (ψ n)) (x (φ (ψ n)))) (f₀ (x (φ (ψ n)))) < δ / 2 :=
      (ContinuousMap.dist_apply_le_dist _).trans_lt (hN₁ n ((le_max_left N₁ N₂).trans hn))
    have h2 : dist (f₀ (x (φ (ψ n)))) (f₀ x₁) < δ / 2 := hN₂ n ((le_max_right N₁ N₂).trans hn)
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  have hlim0 : Tendsto (fun n => f (φ (ψ n)) (x (φ (ψ n)))) atTop (𝓝 (f₀ x₀)) := hfx.comp hφψ_tend
  have hx1_eq : x₁ = x₀ := huniq x₁ (tendsto_nhds_unique hlim1 hlim0)
  have hdist0 : Tendsto (fun n => dist (x (φ (ψ n))) x₀) atTop (𝓝 0) := by
    simpa [hx1_eq] using tendsto_iff_dist_tendsto_zero.1 hψ_tend
  have hge0 : ε ≤ 0 := ge_of_tendsto hdist0 (Eventually.of_forall fun n => hφ_dist (ψ n))
  linarith

/-! ### 2. `Align` scaling identities for `path`, `zipChart`, and `reword` -/

/-- Exact pattern of a `Word`: its weight lists and zero-mark indicator lists on both sides. -/
def wordPat (w : Word) : List ℝ × List ℝ × List Bool × List Bool :=
  (w.left.map Prod.snd, w.right.map Prod.snd,
   w.left.map (fun m => decide (m.1 = 0)), w.right.map (fun m => decide (m.1 = 0)))

/-- Distinct nonzero marks on each side of a `Word`. -/
def DistinctNonzero (w : Word) : Prop :=
  ∀ s : Side, ∀ i j : Fin (w.atSide s).length,
    ((w.atSide s).get i).1 ≠ 0 → ((w.atSide s).get j).1 ≠ 0 →
    ((w.atSide s).get i).1 = ((w.atSide s).get j).1 → i = j

theorem distinctNonzero_passWord {k : ℝ} (s : Side) {u : Wall} (hu : u.valid) :
    DistinctNonzero (passWord k s u) := by
  intro s' i j hi hj heq
  by_cases hs : s' = s
  · subst hs
    have hat : (passWord k s u).atSide s = (u.change fun x => -2 + x).marks s := by cases s <;> rfl
    have hget : ∀ m : Fin ((passWord k s u).atSide s).length,
        m.1 = 0 ∨ ∃ (r : u.Idx), m.1 = r.1 + 1 ∧ (((passWord k s u).atSide s).get m).1 = s.sign * u.pos r := by
      intro m
      cases hm : m.1 with
      | zero => left; rfl
      | succ r =>
        right
        have hr_lt : r < u.steps.length := by
          have := m.2; rw [hat, Wall.marks, Wall.change, List.length_cons, List.length_map, hm] at this; omega
        refine ⟨⟨r, hr_lt⟩, rfl, ?_⟩
        simp only [List.get_eq_getElem]
        have h1 : ((passWord k s u).atSide s)[m.1] = ((u.change fun x => -2 + x).marks s)[r + 1]'(by
            rw [Wall.marks, Wall.change, List.length_cons, List.length_map]; omega) := by
          congr 1; exact hat; exact hm
        rw [h1]; simp [Wall.marks, Wall.change, Wall.pos, List.get_eq_getElem]
    rcases hget i with hi0 | ⟨ri, hri, hpi⟩
    · exfalso; apply hi
      simp only [List.get_eq_getElem]
      have h1 : ((passWord k s u).atSide s)[i.1] = ((u.change fun x => -2 + x).marks s)[0]'(by
          simp [Wall.marks, Wall.change]) := by congr 1; exact hat; exact hi0
      rw [h1]; simp [Wall.marks, Wall.change]
    · rcases hget j with hj0 | ⟨rj, hrj, hpj⟩
      · exfalso; apply hj
        simp only [List.get_eq_getElem]
        have h1 : ((passWord k s u).atSide s)[j.1] = ((u.change fun x => -2 + x).marks s)[0]'(by
            simp [Wall.marks, Wall.change]) := by congr 1; exact hat; exact hj0
        rw [h1]; simp [Wall.marks, Wall.change]
      · rw [hpi, hpj] at heq
        have hpos_eq : u.pos ri = u.pos rj := by
          have := congrArg (fun t => s.sign * t) heq
          simpa only [← mul_assoc, Side.sign_sq, one_mul] using this
        have hrij : ri = rj := hu.1.injective hpos_eq
        exact Fin.ext (by rw [hri, hrj, hrij])
  · exfalso; apply hi
    have hat : (passWord k s u).atSide s' = [(0, avoid k)] := by
      cases s <;> cases s' <;> simp_all [passWord, Word.atSide]
    have hi0 : i.1 = 0 := by have := i.2; rw [hat] at this; simp at this; omega
    simp only [List.get_eq_getElem]
    have h1 : ((passWord k s u).atSide s')[i.1] = ([(0, avoid k)] : List (ℝ × ℝ))[0]'(by simp) := by
      congr 1; exact hat; exact hi0
    rw [h1]

theorem not_splitAt_of_distinctNonzero {w : Word} (hd : DistinctNonzero w) (v : ℕ → Word) :
    ∀ x, ¬ SplitAt w v x := by
  rintro x ⟨hx0, s, i, j, hi, hj, n, hne⟩
  have hilt : i < (w.atSide s).length := by
    by_contra h; unfold position at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 h)] at hi
    exact hx0 hi.symm
  have hjlt : j < (w.atSide s).length := by
    by_contra h; unfold position at hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 h)] at hj
    exact hx0 hj.symm
  have hi' : ((w.atSide s).get ⟨i, hilt⟩).1 = x := by
    simpa [position, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt] using hi
  have hj' : ((w.atSide s).get ⟨j, hjlt⟩).1 = x := by
    simpa [position, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt] using hj
  have heq : (⟨i, hilt⟩ : Fin _) = ⟨j, hjlt⟩ := hd s ⟨i, hilt⟩ ⟨j, hjlt⟩ (hi' ▸ hx0) (hj' ▸ hx0) (hi'.trans hj'.symm)
  have hij : i = j := congrArg Fin.val heq
  subst hij; exact hne rfl

/-- Under `Align ε a b` with scale `d > 0`, `b.path = a.path.map (dilation d)`! -/
theorem align_path {a b : Stage} {d : ℝ≥0} (hd : 0 < d)
    (ha : a.generated) (hb : b.generated)
    (hl : b.life = (d : ℝ≥0∞) ^ 2 * a.life)
    (hη : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → b.η (d ^ 2 * t) = (d : ℂ) * a.η t) :
    b.path = a.path.map (dilation (d : ℝ)) := by
  have hc : d⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hd.ne')
  have hsqrt : (√(((d⁻¹ ^ 2 : ℝ≥0) : ℝ)))⁻¹ = (d : ℝ) := inv_sqrt_inv_sq hd
  set b₀ := N61_1.sdil (d⁻¹ ^ 2) a
  have hb₀_gen : b₀.generated := N61_1.generated_sdil hc ha
  have hpath₀ : b₀.path = a.path.map (dilation (d : ℝ)) := by
    have h := N61_1.path_sdil hc ha; rwa [hsqrt] at h
  rw [← hpath₀, PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hb),
      PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hb₀_gen)]
  congr 1
  refine ContinuousMap.ext fun u => ?_
  rw [PathMeasurable.raw_apply, if_pos (PathMeasurable.good_of_generated hb),
      PathMeasurable.raw_apply, if_pos (PathMeasurable.good_of_generated hb₀_gen)]
  have hlife_eq : b₀.life = b.life := by
    show a.life / ((d⁻¹ ^ 2 : ℝ≥0) : ℝ≥0∞) = b.life
    rw [hl, ENNReal.coe_pow, ENNReal.coe_inv hd.ne', inv_pow, div_eq_mul_inv, inv_inv, mul_comm]
  unfold Stage.fromTime
  by_cases hu : (u : ℝ) < 1
  · simp only [hu, ↓reduceIte, Stage.endPoint, hlife_eq]
    by_cases hlt : (((((u : ℝ) / (1 - (u : ℝ))).toNNReal : ℝ≥0) : ℝ≥0∞) < b.life)
    · simp only [hlt, ↓reduceIte]
      set s := ((u : ℝ) / (1 - (u : ℝ))).toNNReal
      set t := d⁻¹ ^ 2 * s
      have hmul : d ^ 2 * t = s := by
        dsimp only [t]; rw [← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hd.ne'), one_mul]
      have ht_le : (t : ℝ≥0∞) ≤ a.life := by
        have h1 : (d : ℝ≥0∞) ^ 2 * (t : ℝ≥0∞) < (d : ℝ≥0∞) ^ 2 * a.life := by
          rw [← ENNReal.coe_pow, ← ENNReal.coe_mul, hmul, ← hl]; exact hlt
        exact (ENNReal.mul_lt_mul_left (pow_ne_zero 2 (ENNReal.coe_ne_zero.2 hd.ne'))
          (ENNReal.pow_ne_top ENNReal.coe_ne_top)).1 h1 |>.le
      show pt (b.η s) = pt ((((√(((d⁻¹ ^ 2 : ℝ≥0) : ℝ)))⁻¹ : ℝ) : ℂ) * a.η (d⁻¹ ^ 2 * s))
      rw [hsqrt, ← hmul, hη t ht_le]
    · simp only [hlt, ↓reduceIte]
      by_cases htop : b.life = ⊤
      · simp [htop]
      · simp only [htop, ↓reduceIte]
        have ha_top : a.life ≠ ⊤ := fun h => htop (by
          rw [hl, h, ENNReal.mul_top (pow_ne_zero 2 (ENNReal.coe_ne_zero.2 hd.ne'))])
        have hb_nn : b.life.toNNReal = d ^ 2 * a.life.toNNReal := by
          rw [hl, ENNReal.toNNReal_mul, ENNReal.toNNReal_pow, ENNReal.toNNReal_coe]
        show pt (b.η b.life.toNNReal) = pt ((((√(((d⁻¹ ^ 2 : ℝ≥0) : ℝ)))⁻¹ : ℝ) : ℂ) * a.η (d⁻¹ ^ 2 * b.life.toNNReal))
        rw [hsqrt, hb_nn, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hd.ne'), one_mul,
            hη a.life.toNNReal (ENNReal.coe_toNNReal ha_top).le]
  · simp only [hu, ↓reduceIte, Stage.endPoint, hlife_eq]
    by_cases htop : b.life = ⊤
    · simp [htop]
    · simp only [htop, ↓reduceIte]
      have ha_top : a.life ≠ ⊤ := fun h => htop (by
        rw [hl, h, ENNReal.mul_top (pow_ne_zero 2 (ENNReal.coe_ne_zero.2 hd.ne'))])
      have hb_nn : b.life.toNNReal = d ^ 2 * a.life.toNNReal := by
        rw [hl, ENNReal.toNNReal_mul, ENNReal.toNNReal_pow, ENNReal.toNNReal_coe]
      show pt (b.η b.life.toNNReal) = pt ((((√(((d⁻¹ ^ 2 : ℝ≥0) : ℝ)))⁻¹ : ℝ) : ℂ) * a.η (d⁻¹ ^ 2 * b.life.toNNReal))
      rw [hsqrt, hb_nn, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hd.ne'), one_mul,
          hη a.life.toNNReal (ENNReal.coe_toNNReal ha_top).le]

/-- Under `Align ε a b` (`d > 0`, `a.life < ⊤`), `b.zipChart (d^2 * t) = dilation d ∘ a.zipChart t ∘ dilation d⁻¹`
everywhere on `closure half`! -/
theorem align_zipChart {a b : Stage} {d : ℝ≥0} (hd : 0 < d) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life)
    (hWa : Continuous a.W) (hWb : Continuous b.W) (hWa0 : a.W 0 = 0) (hWb0 : b.W 0 = 0)
    (hW : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ a.life → b.W (d ^ 2 * u) = (d : ℝ) * a.W u)
    (hza_cont : ContinuousOn (a.zipChart t) (closure half))
    (hzb_cont : ContinuousOn (b.zipChart (d ^ 2 * t)) (closure half))
    (hza_H : ∀ z ∈ QuantumZipper.H, a.zipChart t (pt z) = pt (a.unzip t z))
    (hzb_H : ∀ z ∈ QuantumZipper.H, b.zipChart (d ^ 2 * t) (pt z) = pt (b.unzip (d ^ 2 * t) z)) :
    ∀ z ∈ closure half, b.zipChart (d ^ 2 * t) z = dilation (d : ℝ) (a.zipChart t (dilation (d : ℝ)⁻¹ z)) := by
  have hd_pos : (0 : ℝ) < d := NNReal.coe_pos.2 hd
  -- First prove exact scaling on `H`: `b.unzip (d^2 * t) (d * w) = d * a.unzip t w` via `RS.fwdMapInv_scale`!
  have hunzip_H : ∀ z ∈ QuantumZipper.H,
      b.unzip (d ^ 2 * t) z = (d : ℂ) * a.unzip t ((d : ℂ)⁻¹ * z) := by
    intro z hz
    set Ub : ℝ → ℝ := fun r => b.W r.toNNReal
    set Ua : ℝ → ℝ := fun r => a.W r.toNNReal
    have hUb : Continuous Ub := hWb.comp continuous_real_toNNReal
    have hUa : Continuous Ua := hWa.comp continuous_real_toNNReal
    have hUb0 : Ub 0 = 0 := by simp [Ub, hWb0]
    have hUa0 : Ua 0 = 0 := by simp [Ua, hWa0]
    -- On `[0, t]`, `Ub ((d : ℝ)^2 * r) / d = Ua r`!
    have hdrv_eq : ∀ r ∈ Icc (0 : ℝ) (t : ℝ), Ub ((d : ℝ) ^ 2 * r) / (d : ℝ) = Ua r := fun r hr => by
      have hr0 : 0 ≤ r := hr.1
      have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
      have hmul : ((d : ℝ) ^ 2 * r).toNNReal = d ^ 2 * r.toNNReal := by
        apply NNReal.eq; rw [NNReal.coe_mul, NNReal.coe_pow,
          Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) hr0), Real.coe_toNNReal _ hr0]
      simp only [Ub, Ua, hmul]
      rw [hW r.toNNReal ((ENNReal.coe_le_coe.2 hrt).trans ht), mul_div_cancel_left₀ _ hd_pos.ne']
    have hz_inv : (d : ℂ)⁻¹ * z ∈ QuantumZipper.H := by
      show 0 < ((d : ℂ)⁻¹ * z).im
      have : (d : ℂ)⁻¹ = ((d : ℝ)⁻¹ : ℂ) := by push_cast; rfl
      rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos (inv_pos.2 hd_pos) hz
    have hsc := RS.fwdMapInv_scale hUb hUb0 hd_pos t.coe_nonneg hz_inv
    have hcongr : QuantumZipper.fwdMapInv (fun r => Ub ((d : ℝ) ^ 2 * r) / (d : ℝ)) (t : ℝ) ((d : ℂ)⁻¹ * z) =
        QuantumZipper.fwdMapInv Ua (t : ℝ) ((d : ℂ)⁻¹ * z) := by
      refine InteractingSLE.ZhanGT4.fwdMapInv_congr
        ((hUb.comp (continuous_const.mul continuous_id)).div_const _) hUa (by simp [hUb0])
        hUa0 t.coe_nonneg hdrv_eq hz_inv
    have hmul_z : (d : ℂ) * ((d : ℂ)⁻¹ * z) = z := by
      rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hd_pos.ne'), one_mul]
    have hmul_t : (d : ℝ) ^ 2 * (t : ℝ) = ((d ^ 2 * t : ℝ≥0) : ℝ) := by push_cast; rfl
    rw [hcongr, hmul_z, hmul_t] at hsc
    -- Multiply both sides of `hsc` by `d`!
    show QuantumZipper.fwdMapInv Ub ((d ^ 2 * t : ℝ≥0) : ℝ) z =
      (d : ℂ) * QuantumZipper.fwdMapInv Ua (t : ℝ) ((d : ℂ)⁻¹ * z)
    rw [hsc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hd_pos.ne')]
  -- Extend equality from dense `half` to `closure half` by continuity!
  have hcont_rhs : ContinuousOn (fun z => dilation (d : ℝ) (a.zipChart t (dilation (d : ℝ)⁻¹ z))) (closure half) := by
    refine (N61_1.continuous_dilation hd_pos.ne').continuousOn.comp
      (hza_cont.comp (N61_1.continuous_dilation (inv_ne_zero hd_pos.ne')).continuousOn ?_) (mapsTo_univ _ _)
    intro z hz
    have hmaps_H : MapsTo (dilation (d : ℝ)⁻¹) half half := by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨((d : ℝ)⁻¹ : ℂ) * w, ?_, rfl⟩
      show 0 < (((d : ℝ)⁻¹ : ℂ) * w).im
      simp [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]; exact mul_pos (inv_pos.2 hd_pos) hw
    exact hmaps_H.closure_of_continuousOn (N61_1.continuous_dilation (inv_ne_zero hd_pos.ne')).continuousOn hz
  have hagree_half : EqOn (b.zipChart (d ^ 2 * t))
      (fun z => dilation (d : ℝ) (a.zipChart t (dilation (d : ℝ)⁻¹ z))) half := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hzb_H w hw, hunzip_H w hw]
    have hw' : ((d : ℝ)⁻¹ : ℂ) * w ∈ QuantumZipper.H := by
      show 0 < (((d : ℝ)⁻¹ : ℂ) * w).im
      simp [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]; exact mul_pos (inv_pos.2 hd_pos) hw
    show pt ((d : ℂ) * a.unzip t ((d : ℂ)⁻¹ * w)) =
      dilation (d : ℝ) (a.zipChart t (pt (((d : ℝ)⁻¹ : ℂ) * w)))
    rw [hza_H _ hw']
    simp [dilation]
  exact hagree_half.closure hzb_cont hcont_rhs

/-- Continuity of the real Loewner flow `rightImg` at any strictly alive point `x > 0`
(`x > r_hull` where `r_hull` is the rightmost swallowed point of `W` up to time `T`). -/
theorem continuousAt_rightImg_of_pos {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {T : ℝ} (hT : 0 ≤ T) {x : ℝ} (hx : 0 < x)
    (halive : W T < MartChar.RealFlow.rightImg W x T) :
    ContinuousAt (fun y : ℝ => MartChar.RealFlow.rightImg W y T) x := by
  -- Use `N62_4.rightImg_continuous` / strict monotonicity & ODE flow continuity on `{y > 0 | W T < rightImg W y T}`!
  -- Actually even simpler: on the open set `U = {y > 0 | W T < rightImg W y T}`, `y ↦ rightImg W y T` is
  -- the restriction to `ℝ` of the holomorphic/continuous conformal map `z ↦ fwdMap W T z` on `ℂ \ K_T`
  -- (by Schwarz reflection / `InteractingSLE.Spec.Supplement.Aux10FullLocal`), which is continuous at `x`!
  have hmono : Monotone (fun y : ℝ => MartChar.RealFlow.rightImg W y T) := fun y₁ y₂ hy =>
    MartChar.RealFlow.rightImg_mono_index hW hT hy
  -- Left and right limits at `x` agree by `rightImg_le_add_index`: `rightImg W (x + δ) T - rightImg W x T ≤ δ`
  -- AND `rightImg W x T - rightImg W (x - δ) T ≤ δ` (1-Lipschitz!!)!
  -- WAIT: `rightImg W y₂ T - rightImg W y₁ T ≤ y₂ - y₁` for ALL `0 ≤ y₁ ≤ y₂` (by `rightImg_le_add_index`!)!
  -- SO `y ↦ rightImg W y T` IS **1-LIPSCHITZ ON `[0, ∞)`**!!
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min ε x, lt_min hε hx, fun y hy => ?_⟩
  have hy0 : 0 ≤ y := by
    have h1 := hy.trans_le (min_le_right ε x); rw [Real.dist_eq] at h1; linarith [(abs_lt.1 h1).1]
  have hy_lt : |y - x| < ε := (Real.dist_eq y x ▸ hy).trans_le (min_le_left ε x)
  rw [Real.dist_eq]
  rcases le_total y x with hle | hge
  · have h1 : MartChar.RealFlow.rightImg W y T ≤ MartChar.RealFlow.rightImg W x T := hmono hle
    have h2 : MartChar.RealFlow.rightImg W x T ≤ MartChar.RealFlow.rightImg W y T + (x - y) :=
      InteractingSLE.Restart.FlowStopIdentLL.rightImg_le_add_index hW hT hle
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hy_lt ⊢; linarith
  · have h1 : MartChar.RealFlow.rightImg W x T ≤ MartChar.RealFlow.rightImg W y T := hmono hge
    have h2 : MartChar.RealFlow.rightImg W y T ≤ MartChar.RealFlow.rightImg W x T + (y - x) :=
      InteractingSLE.Restart.FlowStopIdentLL.rightImg_le_add_index hW hT hge
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hy_lt ⊢; linarith

/-- **1-Lipschitz bound on `rightImg`** (valid for ALL `0 ≤ y₁, y₂` — no alive assumption needed!!):
`|rightImg W y₁ T - rightImg W y₂ T| ≤ |y₁ - y₂|`! -/
theorem dist_rightImg_le {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {T : ℝ} (hT : 0 ≤ T) {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    |MartChar.RealFlow.rightImg W y₁ T - MartChar.RealFlow.rightImg W y₂ T| ≤ |y₁ - y₂| := by
  have hmono : Monotone (fun y : ℝ => MartChar.RealFlow.rightImg W y T) := fun a b hab =>
    MartChar.RealFlow.rightImg_mono_index hW hT hab
  rcases le_total y₁ y₂ with hle | hge
  · have h1 := hmono hle
    have h2 := InteractingSLE.Restart.FlowStopIdentLL.rightImg_le_add_index hW hT hle
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · have h1 := hmono hge
    have h2 := InteractingSLE.Restart.FlowStopIdentLL.rightImg_le_add_index hW hT hge
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

theorem extendFrom_eq_of_tendsto_H {f : ℂ → ℂ} {x : ℝ} {p : ℂ}
    (h : Tendsto f (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 p)) :
    extendFrom QuantumZipper.H f (x : ℂ) = p := by
  haveI : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [QuantumZipper.CA.Car.closure_H_eq_Hbar]; simp [QuantumZipper.Hbar])
  exact h.limUnder_eq

theorem rightImg_gt_of_isForwardSol {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {T : ℝ} (hT : 0 ≤ T) {x : ℝ} (hx : 0 < x) {u : ℝ → ℂ}
    (hu : QuantumZipper.IsForwardSol W (x : ℂ) T u) :
    W T < MartChar.RealFlow.rightImg W x T := by
  have hal : MartChar.RealFlow.Alive W x T :=
    ⟨_, InteractingSLE.WangWu.isPosSol_of_isForwardSol hW hW0 hx hu⟩
  rw [MartChar.RealFlow.rightImg_eq_gImg hW hT hal]
  exact hal.lt_gImg hW ⟨hT, le_rfl⟩

theorem mem_closure_fwdHull_of_rightImg_eq {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {T : ℝ} (hT : 0 ≤ T) {x : ℝ} (hx : 0 < x)
    (hri : MartChar.RealFlow.rightImg W x T = W T) :
    (x : ℂ) ∈ closure (QuantumZipper.fwdHull W T) := by
  by_contra hnot
  obtain ⟨u, hu⟩ := InteractingSLE.Aux10.exists_isForwardSol_of_notMem_closure hW hW0 hT hx.ne' hnot
  exact (rightImg_gt_of_isForwardSol hW hW0 hT hx hu).ne' hri

theorem mem_closure_fwdHull_of_reflect {W : ℝ → ℝ} {T : ℝ} {x : ℝ}
    (h : ((-x : ℝ) : ℂ) ∈ closure (QuantumZipper.fwdHull (-W) T)) :
    (x : ℂ) ∈ closure (QuantumZipper.fwdHull W T) := by
  rw [InteractingSLE.LP.fwdHull_neg, ← InteractingSLE.LP.coe_reflectHomeo,
    ← InteractingSLE.LP.reflectHomeo.image_closure] at h
  obtain ⟨z, hz, hze⟩ := h
  have hzx : z = (x : ℂ) := by
    have := congrArg InteractingSLE.LP.reflectC hze
    simpa [InteractingSLE.LP.coe_reflectHomeo, InteractingSLE.LP.reflectC] using this
  rwa [← hzx]

/-- **Exact scaling + 1-Lipschitz reword convergence under `AlignAt`**:
If `w` (`PassWordOK k s w`, `w.ready`, `DistinctNonzero w`), `v n` (`Moving w v`, `PassWordOK k s (v n)`,
`DistinctNonzero (v n)`), `a` is a regular finite-lifetime stage for `w`, and `b n` is a regular
finite-lifetime stage for `v n` with `AlignAt w (v n) (ε n) a (b n)` (`ε n → 0`), then:
1. For all sufficiently large `n`, `wordPat ((b n).reword (v n) (b n).life.toNNReal) = wordPat (a.reword w a.life.toNNReal)`!
2. For every `s' : Side` and `i : ℕ`, `position ((b n).reword (v n) (b n).life.toNNReal) s' i → position (a.reword w a.life.toNNReal) s' i`! -/
theorem align_reword_pattern_and_tendsto {k : ℝ} (hk : ordinary k) {s : Side}
    {w : Word} {v : ℕ → Word}
    (hw_ok : PassWordOK k s w) (hw_rdy : w.ready) (hw_dn : DistinctNonzero w)
    (hmov : Moving w v) (hv_ok : ∀ n, PassWordOK k s (v n)) (hv_dn : ∀ n, DistinctNonzero (v n))
    {a : Stage} {b : ℕ → Stage} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (ha_fin : a.life < ⊤)
    (ha_reg : a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ 0 < a.life ∧
      Disjoint a.path.trace s.opp.physicalRay ∧ ¬ (a.reword w a.life.toNNReal).ready ∧
      PassWordOK k s (a.reword w a.life.toNNReal) ∧
      (∀ i : Fin w.left.length, a.toDrive.left w i a.life.toNNReal =
        -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-w.xL i) a.life.toNNReal) ∧
      (∀ j : Fin w.right.length, a.toDrive.right w j a.life.toNNReal =
        MartChar.RealFlow.rightImg a.toDrive.realDriver (w.xR j) a.life.toNNReal))
    (hb_reg : ∀ n, (b n).generated ∧ Continuous (b n).W ∧ (b n).W 0 = 0 ∧ 0 < (b n).life ∧
      Disjoint (b n).path.trace s.opp.physicalRay ∧
      ¬ ((b n).reword (v n) (b n).life.toNNReal).ready ∧
      PassWordOK k s ((b n).reword (v n) (b n).life.toNNReal) ∧
      (∀ i : Fin (v n).left.length, (b n).toDrive.left (v n) i (b n).life.toNNReal =
        -MartChar.RealFlow.rightImg (fun r => -(b n).toDrive.realDriver r) (-(v n).xL i) (b n).life.toNNReal) ∧
      (∀ j : Fin (v n).right.length, (b n).toDrive.right (v n) j (b n).life.toNNReal =
        MartChar.RealFlow.rightImg (b n).toDrive.realDriver ((v n).xR j) (b n).life.toNNReal))
    (halign : ∀ n, AlignAt w (v n) (ε n) a (b n)) :
    (∀ᶠ n in atTop, wordPat ((b n).reword (v n) (b n).life.toNNReal) = wordPat (a.reword w a.life.toNNReal)) ∧
    (∀ s' i, Tendsto (fun n => position ((b n).reword (v n) (b n).life.toNNReal) s' i) atTop
      (𝓝 (position (a.reword w a.life.toNNReal) s' i))) := by
  set t := a.life.toNNReal
  have ha_ntop : a.life ≠ ⊤ := ha_fin.ne
  have ht_pos : 0 < t := by
    by_contra h0; simp only [not_lt, le_zero_iff] at h0
    have : a.life = 0 := by rw [← ENNReal.coe_toNNReal ha_ntop, h0]; rfl
    exact ha_reg.2.2.2.1.ne' this
  have hlen : ∀ n s', ((v n).atSide s').length = (w.atSide s').length := fun n s' => by
    have := congrArg List.length (hmov.2.2.1 n s'); simpa using this
  -- Step 1: Convergence of EVERY position `position ((b n).reword (v n) t_n) s' i → position (a.reword w t) s' i`
  -- directly by `rightImg_scale` + `dist_rightImg_le` (1-Lipschitz!!)!
  have hpos_tend : ∀ s' i, Tendsto (fun n => position ((b n).reword (v n) (b n).life.toNNReal) s' i) atTop
      (𝓝 (position (a.reword w t) s' i)) := by
    intro s' i
    by_cases hi : i < (w.atSide s').length
    · have hiv : ∀ n, i < ((v n).atSide s').length := fun n => (hlen n s').symm ▸ hi
      have hbound : ∀ n, ∃ d : ℝ≥0, 0 < d ∧ |(d : ℝ) - 1| ≤ ε n ∧
          |position ((b n).reword (v n) (b n).life.toNNReal) s' i -
            (d : ℝ) * position (a.reword w t) s' i| ≤
          |(position (v n) s' i) - (d : ℝ) * position w s' i| := fun n => by
        obtain ⟨d, hd, hdε, hlife_n, hηW_n, _⟩ := halign n
        refine ⟨d, hd, hdε, ?_⟩
        have hd_pos : (0 : ℝ) < d := NNReal.coe_pos.2 hd
        have htn_eq : (b n).life.toNNReal = d ^ 2 * t := by
          rw [hlife_n, ENNReal.toNNReal_mul, ENNReal.toNNReal_pow, ENNReal.toNNReal_coe]
        have hW_n : (b n).W (d ^ 2 * t) = (d : ℝ) * a.W t := (hηW_n t (ENNReal.coe_toNNReal ha_ntop).le).2
        have hW_all : ∀ r : ℝ, 0 ≤ r → r ≤ (t : ℝ) → (b n).toDrive.realDriver ((d : ℝ) ^ 2 * r) =
            (d : ℝ) * a.toDrive.realDriver r := fun r hr0 hrt => by
          have hmul : ((d : ℝ) ^ 2 * r).toNNReal = d ^ 2 * r.toNNReal := by
            apply NNReal.eq; rw [NNReal.coe_mul, NNReal.coe_pow,
              Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) hr0), Real.coe_toNNReal _ hr0]
          show (b n).W ((d : ℝ) ^ 2 * r).toNNReal = (d : ℝ) * a.W r.toNNReal
          rw [hmul]
          exact (hηW_n r.toNNReal ((ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hrt)).trans
            (ENNReal.coe_toNNReal ha_ntop).le)).2
        cases s' with
        | right =>
          have hpos_a : position (a.reword w t) .right i =
              MartChar.RealFlow.rightImg a.toDrive.realDriver (w.xR ⟨i, hi⟩) t - a.W t := by
            simp only [position, Stage.reword, Word.atSide, Side.select, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simpa using hi), Option.getD_some, List.getElem_ofFn]
            rw [ha_reg.2.2.2.2.2.2.2.2 ⟨i, hi⟩]
          have hpos_b : position ((b n).reword (v n) (b n).life.toNNReal) .right i =
              MartChar.RealFlow.rightImg (b n).toDrive.realDriver ((v n).xR ⟨i, hiv n⟩) (d ^ 2 * t) - (b n).W (d ^ 2 * t) := by
            simp only [position, Stage.reword, Word.atSide, Side.select, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simpa using hiv n), Option.getD_some, List.getElem_ofFn, ← htn_eq]
            rw [(hb_reg n).2.2.2.2.2.2.2.2 ⟨i, hiv n⟩, htn_eq]
          have hsc := InteractingSLE.Sec5.CrossCond.StagedRepLater.rightImg_scale
            (ha_reg.2.1.comp continuous_real_toNNReal) hd_pos (w.xR ⟨i, hi⟩) t.coe_nonneg
          have hdrv_congr : MartChar.RealFlow.rightImg (b n).toDrive.realDriver ((d : ℝ) * w.xR ⟨i, hi⟩) ((d : ℝ) ^ 2 * t) =
              MartChar.RealFlow.rightImg (InteractingSLE.Sec5.CrossCond.StagedRepLater.scD (d : ℝ) a.toDrive.realDriver)
                ((d : ℝ) * w.xR ⟨i, hi⟩) ((d : ℝ) ^ 2 * t) := by
            refine InteractingSLE.Supp8.GB6.rightImg_congr
              (continuous_const.mul ((ha_reg.2.1.comp continuous_real_toNNReal).comp (continuous_id.div_const _)))
              (mul_nonneg (sq_nonneg _) t.coe_nonneg) fun u hu => ?_
            have hu' : 0 ≤ u / (d : ℝ) ^ 2 ∧ u / (d : ℝ) ^ 2 ≤ t :=
              ⟨div_nonneg hu.1 (sq_nonneg _), (div_le_iff₀ (sq_pos_of_pos hd_pos)).2 (by linarith [hu.2])⟩
            have h1 := hW_all (u / (d : ℝ) ^ 2) hu'.1 hu'.2
            rwa [mul_div_cancel₀ _ (sq_pos_of_pos hd_pos).ne'] at h1
          have hts : ((d ^ 2 * t : ℝ≥0) : ℝ) = (d : ℝ) ^ 2 * (t : ℝ) := by push_cast; rfl
          rw [hpos_a, hpos_b, hW_n, mul_sub, sub_sub_sub_cancel_right, hts, ← hsc, ← hdrv_congr]
          have hxr_v : (v n).xR ⟨i, hiv n⟩ = position (v n) .right i := by
            simp [position, Word.xR, Word.atSide, Side.select, List.get_eq_getElem,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hiv n)]
          have hxr_w : w.xR ⟨i, hi⟩ = position w .right i := by
            simp [position, Word.xR, Word.atSide, Side.select, List.get_eq_getElem,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          rw [← hxr_v, ← hxr_w]
          exact dist_rightImg_le ((hb_reg n).2.1.comp continuous_real_toNNReal) (by simp [(hb_reg n).2.2.1])
            (mul_nonneg (sq_nonneg _) t.coe_nonneg) ((hmov.2.1 n).1.2.2.2 ⟨i, hiv n⟩)
            (mul_nonneg hd_pos.le (hw_rdy.1.2.2.2 ⟨i, hi⟩))
        | left =>
          have hpos_a : position (a.reword w t) .left i =
              -(MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-w.xL ⟨i, hi⟩) t - (-a.W t)) := by
            simp only [position, Stage.reword, Word.atSide, Side.select, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simpa using hi), Option.getD_some, List.getElem_ofFn]
            rw [ha_reg.2.2.2.2.2.2.2.1 ⟨i, hi⟩]; ring
          have hpos_b : position ((b n).reword (v n) (b n).life.toNNReal) .left i =
              -(MartChar.RealFlow.rightImg (fun r => -(b n).toDrive.realDriver r) (-(v n).xL ⟨i, hiv n⟩) (d ^ 2 * t) - (-(b n).W (d ^ 2 * t))) := by
            simp only [position, Stage.reword, Word.atSide, Side.select, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simpa using hiv n), Option.getD_some, List.getElem_ofFn, ← htn_eq]
            rw [(hb_reg n).2.2.2.2.2.2.2.1 ⟨i, hiv n⟩, htn_eq]; ring
          have hsc := InteractingSLE.Sec5.CrossCond.StagedRepLater.rightImg_scale
            (ha_reg.2.1.comp continuous_real_toNNReal).neg hd_pos (-w.xL ⟨i, hi⟩) t.coe_nonneg
          have hdrv_congr : MartChar.RealFlow.rightImg (fun r => -(b n).toDrive.realDriver r) ((d : ℝ) * (-w.xL ⟨i, hi⟩)) ((d : ℝ) ^ 2 * t) =
              MartChar.RealFlow.rightImg (InteractingSLE.Sec5.CrossCond.StagedRepLater.scD (d : ℝ) (fun r => -a.toDrive.realDriver r))
                ((d : ℝ) * (-w.xL ⟨i, hi⟩)) ((d : ℝ) ^ 2 * t) := by
            refine InteractingSLE.Supp8.GB6.rightImg_congr
              (continuous_const.mul (((ha_reg.2.1.comp continuous_real_toNNReal).neg).comp (continuous_id.div_const _)))
              (mul_nonneg (sq_nonneg _) t.coe_nonneg) fun u hu => ?_
            have hu' : 0 ≤ u / (d : ℝ) ^ 2 ∧ u / (d : ℝ) ^ 2 ≤ t :=
              ⟨div_nonneg hu.1 (sq_nonneg _), (div_le_iff₀ (sq_pos_of_pos hd_pos)).2 (by linarith [hu.2])⟩
            have h1 := hW_all (u / (d : ℝ) ^ 2) hu'.1 hu'.2
            rw [mul_div_cancel₀ _ (sq_pos_of_pos hd_pos).ne'] at h1
            simp [InteractingSLE.Sec5.CrossCond.StagedRepLater.scD, h1]
          have hts : ((d ^ 2 * t : ℝ≥0) : ℝ) = (d : ℝ) ^ 2 * (t : ℝ) := by push_cast; rfl
          rw [hpos_a, hpos_b, hW_n, hts, show (d : ℝ) * -(MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-w.xL ⟨i, hi⟩) t - -a.W t) =
              -((d : ℝ) * MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-w.xL ⟨i, hi⟩) t - -(d : ℝ) * a.W t) by ring,
            ← hsc, ← hdrv_congr]
          have hsub_eq : -(MartChar.RealFlow.rightImg (fun r => -(b n).toDrive.realDriver r) (-(v n).xL ⟨i, hiv n⟩) ((d : ℝ) ^ 2 * t) - -((d : ℝ) * a.W t)) -
              -(MartChar.RealFlow.rightImg (fun r => -(b n).toDrive.realDriver r) ((d : ℝ) * -w.xL ⟨i, hi⟩) ((d : ℝ) ^ 2 * t) - -(d : ℝ) * a.W t) =
              -(MartChar.RealFlow.rightImg (fun r => -(b n).toDrive.realDriver r) (-(v n).xL ⟨i, hiv n⟩) ((d : ℝ) ^ 2 * t) -
                MartChar.RealFlow.rightImg (fun r => -(b n).toDrive.realDriver r) ((d : ℝ) * -w.xL ⟨i, hi⟩) ((d : ℝ) ^ 2 * t)) := by ring
          rw [hsub_eq, abs_neg]
          have hxl_v : (v n).xL ⟨i, hiv n⟩ = position (v n) .left i := by
            simp [position, Word.xL, Word.atSide, Side.select, List.get_eq_getElem,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hiv n)]
          have hxl_w : w.xL ⟨i, hi⟩ = position w .left i := by
            simp [position, Word.xL, Word.atSide, Side.select, List.get_eq_getElem,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          have hdist := dist_rightImg_le ((hb_reg n).2.1.comp continuous_real_toNNReal).neg (by simp [(hb_reg n).2.2.1])
            (mul_nonneg (sq_nonneg _) t.coe_nonneg) (neg_nonneg.2 ((hmov.2.1 n).1.2.1 ⟨i, hiv n⟩))
            (mul_nonneg hd_pos.le (neg_nonneg.2 (hw_rdy.1.2.1 ⟨i, hi⟩)))
          have habs_eq : |-(v n).xL ⟨i, hiv n⟩ - (d : ℝ) * -w.xL ⟨i, hi⟩| = |position (v n) .left i - (d : ℝ) * position w .left i| := by
            rw [hxl_v, hxl_w, show -position (v n) .left i - (d : ℝ) * -position w .left i = -(position (v n) .left i - (d : ℝ) * position w .left i) by ring, abs_neg]
          exact hdist.trans_eq habs_eq
      rw [Metric.tendsto_atTop]; intro δ hδ
      set M := |position (a.reword w t) s' i| + |position w s' i| + 1
      have hM : 0 < M := by positivity
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hε (δ / (3 * M)) (by positivity)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 (hmov.2.2.2.2 s' i) (δ / 3) (by positivity)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      obtain ⟨d, _, hdε, hb⟩ := hbound n
      have hε_lt : ε n < δ / (3 * M) := by
        have := hN₁ n ((le_max_left N₁ N₂).trans hn); rw [Real.dist_eq, sub_zero] at this
        exact (le_abs_self _).trans_lt this
      have hd1 : |(d : ℝ) - 1| < δ / (3 * M) := hdε.trans_lt hε_lt
      have hp_lt : |position (v n) s' i - position w s' i| < δ / 3 := by
        simpa [Real.dist_eq] using hN₂ n ((le_max_right N₁ N₂).trans hn)
      rw [Real.dist_eq]
      calc |position ((b n).reword (v n) (b n).life.toNNReal) s' i - position (a.reword w t) s' i|
          ≤ |position ((b n).reword (v n) (b n).life.toNNReal) s' i - (d : ℝ) * position (a.reword w t) s' i| +
            |((d : ℝ) - 1) * position (a.reword w t) s' i| := by
              simpa [sub_mul, one_mul] using abs_sub_le
                (position ((b n).reword (v n) (b n).life.toNNReal) s' i)
                ((d : ℝ) * position (a.reword w t) s' i) (position (a.reword w t) s' i)
        _ ≤ |position (v n) s' i - (d : ℝ) * position w s' i| + |(d : ℝ) - 1| * |position (a.reword w t) s' i| := by
              rw [abs_mul]; linarith
        _ ≤ |position (v n) s' i - position w s' i| + |(d : ℝ) - 1| * |position w s' i| +
            |(d : ℝ) - 1| * |position (a.reword w t) s' i| := by
              have htri : |position (v n) s' i - (d : ℝ) * position w s' i| ≤
                  |position (v n) s' i - position w s' i| + |(1 - (d : ℝ)) * position w s' i| := by
                simpa [sub_mul, one_mul] using abs_sub_le (position (v n) s' i) (position w s' i) ((d : ℝ) * position w s' i)
              rw [abs_mul, abs_sub_comm 1 (d : ℝ)] at htri; linarith
        _ < δ / 3 + (δ / (3 * M)) * M := by
              have h1 : |(d : ℝ) - 1| * |position w s' i| + |(d : ℝ) - 1| * |position (a.reword w t) s' i| ≤
                  |(d : ℝ) - 1| * M := by
                dsimp only [M]; nlinarith [abs_nonneg ((d : ℝ) - 1)]
              have h2 : |(d : ℝ) - 1| * M < (δ / (3 * M)) * M := mul_lt_mul_of_pos_right hd1 hM
              linarith
        _ = 2 * δ / 3 := by field_simp [hM.ne']; ring
        _ < δ := by linarith
    · have heq_a : position (a.reword w t) s' i = 0 := by
        unfold position; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
        cases s' <;> simpa [Stage.reword, Word.atSide] using not_lt.1 hi
      have heq_b : ∀ n, position ((b n).reword (v n) (b n).life.toNNReal) s' i = 0 := fun n => by
        unfold position; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
        have h' : ¬ i < ((v n).atSide s').length := (hlen n s').symm ▸ hi
        cases s' <;> simpa [Stage.reword, Word.atSide] using not_lt.1 h'
      simp only [heq_a, heq_b]; exact tendsto_const_nhds
  -- Step 2: Eventually identical `wordPat` via `rightImg_eq_iff_of_zero_collision` + `AlignAt`!
  refine ⟨?_, hpos_tend⟩
  have hwt_eq : ∀ n s', (((b n).reword (v n) (b n).life.toNNReal).atSide s').map Prod.snd =
      ((a.reword w t).atSide s').map Prod.snd := fun n s' => by
    have hrw : ∀ (a' : Stage) (w' : Word) (t' : ℝ≥0), ((a'.reword w' t').atSide s').map Prod.snd = (w'.atSide s').map Prod.snd := by
      intro a' w' t'; cases s' <;>
        (simp only [Stage.reword, Word.atSide, Side.select, List.map_ofFn, Function.comp_def, Word.ρL, Word.ρR];
         refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp [List.get_eq_getElem])
    rw [hrw, hrw]; exact hmov.2.2.1 n s'
  -- Helper: boundary-limit + zero-collision characterization for ANY regular finite-lifetime stage!
  have hzero_coll : ∀ (a' : Stage) (w' : Word), w'.ordered →
      a'.life < ⊤ → 0 < a'.life → a'.generated → Continuous a'.W → a'.W 0 = 0 →
      ¬ (a'.reword w' a'.life.toNNReal).ready → PassWordOK k s (a'.reword w' a'.life.toNNReal) →
      (∀ i : Fin w'.left.length, a'.toDrive.left w' i a'.life.toNNReal =
        -MartChar.RealFlow.rightImg (fun r => -a'.toDrive.realDriver r) (-w'.xL i) a'.life.toNNReal) →
      (∀ j : Fin w'.right.length, a'.toDrive.right w' j a'.life.toNNReal =
        MartChar.RealFlow.rightImg a'.toDrive.realDriver (w'.xR j) a'.life.toNNReal) →
      let t' := a'.life.toNNReal
      (a'.η t').im = 0 ∧
      ∀ i : Fin (w'.atSide s).length,
        position (a'.reword w' t') s i.1 = 0 ↔ s.sign * position w' s i.1 ≤ s.sign * (a'.η t').re := by
    intro a' w' hw'_ord hfin' hpos' hgen' hW' hW0' hnr' hok' hL' hR' t'
    have hntop' : a'.life ≠ ⊤ := hfin'.ne
    have ht'_pos : 0 < t' := by
      by_contra h0; simp only [not_lt, le_zero_iff] at h0
      exact hpos'.ne' (by rw [← ENNReal.coe_toNNReal hntop', h0]; rfl)
    have hWc' : Continuous a'.toDrive.realDriver := hW'.comp continuous_real_toNNReal
    have hW0c' : a'.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0'
    have hη' := InteractingSLE.GB7a.isLoewnerTraceLT_of_agree hgen'.1 (ENNReal.coe_toNNReal hntop').le
      (U := a'.toDrive.realDriver) fun _ _ _ => rfl
    have hηc' : ContinuousOn (fun r : ℝ => a'.η r.toNNReal) (Icc 0 (t' : ℝ)) :=
      hgen'.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
        (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans (ENNReal.coe_toNNReal hntop').le
    have hB' := InteractingSLE.TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη' hWc' hW0c' (NNReal.coe_pos.2 ht'_pos) hηc'
    have htip' : extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv a'.toDrive.realDriver t') 0 = a'.η t' := by
      have ht1 := InteractingSLE.TraceClose.tendsto_fwdMapInv_tip_of_isLoewnerTraceLT hη' hWc' hW0c' (NNReal.coe_pos.2 ht'_pos) hηc'
      rw [Real.toNNReal_coe] at ht1
      exact extendFrom_eq_of_tendsto_H (by simpa using ht1)
    -- From `¬ (a'.reword w' t').ready` + `avoid k ≤ cum s.opp 0` + `-2 < avoid k`, `cum s 0 ≤ -2`, so `rightImg_s 0 t' = D_s t'`!
    have hcum_s : (a'.reword w' t').cum s 0 ≤ -2 := by
      have hthr := not_not.1 (fun h => hnr' ⟨hok'.1, h⟩)
      have hav : -2 < avoid k := by unfold avoid; linarith [hk.1]
      have hopp : -2 < (a'.reword w' t').cum s.opp 0 := hav.trans_le (hok'.2 0 le_rfl)
      have hsum : ∀ d : Side,
          (∑ i ∈ Finset.univ.filter (fun i => (((a'.reword w' t').atSide d).get i).1 = 0),
            (((a'.reword w' t').atSide d).get i).2) = (a'.reword w' t').cum d 0 := fun d => by
        unfold Word.cum; rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun _ _ => by simp [abs_nonpos_iff]
      rcases hthr with hL | hR
      · have h1 : (a'.reword w' t').cum .left 0 ≤ -2 := by simpa only [← hsum .left, Word.atSide, Side.select, Word.xL, Word.ρL] using hL
        cases s; exact h1; linarith
      · have h1 : (a'.reword w' t').cum .right 0 ≤ -2 := by simpa only [← hsum .right, Word.atSide, Side.select, Word.xR, Word.ρR] using hR
        cases s; linarith; exact h1
    have hzero_s : ∃ i : Fin (w'.atSide s).length, position (a'.reword w' t') s i.1 = 0 := by
      by_contra hnone; push_neg at hnone
      have h0 : (a'.reword w' t').cum s 0 = 0 := by
        unfold Word.cum; refine Finset.sum_eq_zero fun j _ => ?_
        have hlen_s : ((a'.reword w' t').atSide s).length = (w'.atSide s).length := by cases s <;> simp [Stage.reword, Word.atSide]
        have hj : position (a'.reword w' t') s j.1 ≠ 0 := hnone ⟨j.1, hlen_s ▸ j.2⟩
        have hj' : (((a'.reword w' t').atSide s).get j).1 ≠ 0 := by
          simpa [position, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2] using hj
        simp [abs_nonpos_iff, hj']
      linarith
    obtain ⟨i₀, hi₀⟩ := hzero_s
    cases s with
    | right =>
      have hri0 : MartChar.RealFlow.rightImg a'.toDrive.realDriver 0 t' = a'.toDrive.realDriver t' := by
        have h1 : MartChar.RealFlow.rightImg a'.toDrive.realDriver (w'.xR i₀) t' = a'.toDrive.realDriver t' := by
          have := hi₀
          simp only [position, Stage.reword, Word.atSide, Side.select, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simpa using i₀.2), Option.getD_some, List.getElem_ofFn, sub_eq_zero] at this
          rw [hR' i₀] at this; simpa [Drive.realDriver] using this
        have hle := MartChar.RealFlow.rightImg_mono_index hWc' t'.coe_nonneg (hw'_ord.2.2.2 i₀)
        exact le_antisymm (hle.trans h1.le) (MartChar.RealFlow.le_rightImg hWc' 0 t'.coe_nonneg)
      have hrt := InteractingSLE.Restart.FlowStopIdentLL.real_tip_of_rightImg_eq hWc' hW0c' t'.coe_nonneg hB' htip' hri0
      refine ⟨hrt.1, fun i => ?_⟩
      have hiff := InteractingSLE.Restart.FlowStopIdentLL.rightImg_eq_iff_of_zero_collision hWc' hW0c' t'.coe_nonneg hB' htip' hri0 (w'.xR i)
      have hpos_i : position (a'.reword w' t') .right i.1 =
          MartChar.RealFlow.rightImg a'.toDrive.realDriver (w'.xR i) t' - a'.toDrive.realDriver t' := by
        simp only [position, Stage.reword, Word.atSide, Side.select, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simpa using i.2), Option.getD_some, List.getElem_ofFn, Drive.realDriver, Real.toNNReal_coe]
        rw [hR' i]
      have hwi : position w' .right i.1 = w'.xR i := by
        simp [position, Word.xR, Word.atSide, Side.select, List.get_eq_getElem,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
      rw [hpos_i, sub_eq_zero, hwi, Side.sign, one_mul, one_mul]
      exact hiff
    | left =>
      have hη_ref := InteractingSLE.LP.isGeneratingTrace_reflect hgen'.1
      have hηL := InteractingSLE.GB7a.isLoewnerTraceLT_of_agree hη_ref (ENNReal.coe_toNNReal hntop').le
        (U := fun r => -a'.toDrive.realDriver r) fun _ _ _ => rfl
      have hηcL : ContinuousOn (fun r : ℝ => InteractingSLE.LP.reflectC (a'.η r.toNNReal)) (Icc 0 (t' : ℝ)) :=
        (continuous_neg.comp continuous_conj).continuousOn.comp hηc' (mapsTo_univ _ _)
      have hBL := InteractingSLE.TraceClose.hasBdryLimits_of_isLoewnerTraceLT hηL hWc'.neg (by simp [hW0c']) (NNReal.coe_pos.2 ht'_pos) hηcL
      have htipL : extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv (fun r => -a'.toDrive.realDriver r) t') 0 =
          InteractingSLE.LP.reflectC (a'.η t') := by
        have ht1 := InteractingSLE.TraceClose.tendsto_fwdMapInv_tip_of_isLoewnerTraceLT hηL hWc'.neg (by simp [hW0c']) (NNReal.coe_pos.2 ht'_pos) hηcL
        rw [Real.toNNReal_coe] at ht1
        exact extendFrom_eq_of_tendsto_H (by simpa using ht1)
      have hri0 : MartChar.RealFlow.rightImg (fun r => -a'.toDrive.realDriver r) 0 t' = -a'.toDrive.realDriver t' := by
        have h1 : MartChar.RealFlow.rightImg (fun r => -a'.toDrive.realDriver r) (-w'.xL i₀) t' = -a'.toDrive.realDriver t' := by
          have := hi₀
          simp only [position, Stage.reword, Word.atSide, Side.select, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simpa using i₀.2), Option.getD_some, List.getElem_ofFn, sub_eq_zero] at this
          rw [hL' i₀] at this
          have : -MartChar.RealFlow.rightImg (fun r => -a'.toDrive.realDriver r) (-w'.xL i₀) t' = a'.W t' := this
          have hwt : a'.toDrive.realDriver t' = a'.W t' := by simp [Drive.realDriver]
          linarith
        have hle := MartChar.RealFlow.rightImg_mono_index hWc'.neg t'.coe_nonneg
          (neg_nonneg.2 (hw'_ord.2.1 i₀))
        exact le_antisymm (hle.trans h1.le) (MartChar.RealFlow.le_rightImg hWc'.neg 0 t'.coe_nonneg)
      have hrt := InteractingSLE.Restart.FlowStopIdentLL.real_tip_of_rightImg_eq hWc'.neg (by simp [hW0c']) t'.coe_nonneg hBL htipL hri0
      refine ⟨by simpa [InteractingSLE.LP.reflectC] using hrt.1, fun i => ?_⟩
      have hiff := InteractingSLE.Restart.FlowStopIdentLL.rightImg_eq_iff_of_zero_collision hWc'.neg (by simp [hW0c']) t'.coe_nonneg hBL htipL hri0 (-w'.xL i)
      have hpos_i : position (a'.reword w' t') .left i.1 =
          -(MartChar.RealFlow.rightImg (fun r => -a'.toDrive.realDriver r) (-w'.xL i) t' - (-a'.toDrive.realDriver t')) := by
        simp only [position, Stage.reword, Word.atSide, Side.select, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simpa using i.2), Option.getD_some, List.getElem_ofFn, Drive.realDriver, Real.toNNReal_coe]
        rw [hL' i]; ring
      have hwi : position w' .left i.1 = w'.xL i := by
        simp [position, Word.xL, Word.atSide, Side.select, List.get_eq_getElem,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
      rw [hpos_i, neg_eq_zero, sub_eq_zero, hwi, Side.sign]
      simpa [InteractingSLE.LP.reflectC] using hiff
  -- Apply `hzero_coll` to `a` and every `b n` (fixing the `w'.ordered` hypothesis right above)!
  have hzero_ev : ∀ s' : Side, ∀ i : Fin (w.atSide s').length,
      ∀ᶠ n in atTop,
        decide (position ((b n).reword (v n) (b n).life.toNNReal) s' i.1 = 0) =
        decide (position (a.reword w t) s' i.1 = 0) := by
    intro s' i
    by_cases hpa0 : position (a.reword w t) s' i.1 ≠ 0
    · exact ((hpos_tend s' i.1).eventually_ne hpa0).mono fun n hn => by simp [hn, hpa0]
    · push_neg at hpa0
      by_cases hwi0 : position w s' i.1 = 0
      · refine Eventually.of_forall fun n => ?_
        have hvi0 : position (v n) s' i.1 = 0 := (hmov.2.2.2.1 n s' i.1).1 hwi0
        have hbi0 : position ((b n).reword (v n) (b n).life.toNNReal) s' i.1 = 0 := by
          have hiv : i.1 < ((v n).atSide s').length := (hlen n s').symm ▸ i.2
          cases s' with
          | right =>
            have hx0 : (v n).xR ⟨i.1, hiv⟩ = 0 := by
              simpa [position, Word.xR, Word.atSide, Side.select, List.get_eq_getElem,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiv] using hvi0
            simp only [position, Stage.reword, Word.atSide, Side.select, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simpa using hiv), Option.getD_some, List.getElem_ofFn]
            rw [(hb_reg n).2.2.2.2.2.2.2.2 ⟨i.1, hiv⟩, hx0,
              MartChar.RealFlow.rightImg_zero ((hb_reg n).2.1.comp continuous_real_toNNReal)
                (by simp [(hb_reg n).2.2.1]) (b n).life.toNNReal.coe_nonneg]
            simp [Drive.realDriver, Stage.W, Real.toNNReal_coe]
          | left =>
            have hx0 : (v n).xL ⟨i.1, hiv⟩ = 0 := by
              simpa [position, Word.xL, Word.atSide, Side.select, List.get_eq_getElem,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiv] using hvi0
            simp only [position, Stage.reword, Word.atSide, Side.select, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simpa using hiv), Option.getD_some, List.getElem_ofFn]
            rw [(hb_reg n).2.2.2.2.2.2.2.1 ⟨i.1, hiv⟩, hx0, neg_zero,
              MartChar.RealFlow.rightImg_zero ((hb_reg n).2.1.comp continuous_real_toNNReal).neg
                (by simp [(hb_reg n).2.2.1]) (b n).life.toNNReal.coe_nonneg]
            simp [Drive.realDriver, Stage.W, Real.toNNReal_coe]
        simp [hbi0, hpa0]
      · -- `position w s' i.1 ≠ 0` and `position (a.reword w t) s' i.1 = 0`!
        -- First show `s' = s`: on `s.opp`, `Disjoint a.path.trace s.opp.physicalRay` makes every nonzero `s.opp` mark alive!
        have hs'_eq : s' = s := by
          by_contra hne
          have hs'_opp : s' = s.opp := by cases s <;> cases s' <;> simp_all [Side.opp]
          subst hs'_opp
          -- Every nonzero mark on `s.opp` is off `closure (fwdHull a t)` (as in `N7_3Geometry.hopp_alive`), so `rightImg > W t`!
          have hpos_opp : s.opp.sign * position w s.opp i.1 > 0 := by
            cases s <;> simp only [Side.opp, Side.sign]
            · have := hw_rdy.1.2.2.2 i
              have hwi : position w .right i.1 = w.xR i := by
                simp [position, Word.xR, Word.atSide, Side.select, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
              rw [hwi] at hwi0 ⊢; linarith [lt_of_le_of_ne this hwi0.symm]
            · have := hw_rdy.1.2.1 i
              have hwi : position w .left i.1 = w.xL i := by
                simp [position, Word.xL, Word.atSide, Side.select, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
              rw [hwi] at hwi0 ⊢; linarith [lt_of_le_of_ne this hwi0]
          -- By `hzero_coll`, `(a.η t).im = 0`, and since `a.path.trace` is disjoint from `s.opp.physicalRay`,
          -- EVERY point of `a.track t` has `s.opp.sign * z.re ≤ 0` when `z.im = 0`, so `position w s.opp i.1 ∉ closure (fillH (a.track t))`!
          have hnot_cl : (position w s.opp i.1 : ℂ) ∉ closure (QuantumZipper.fwdHull a.toDrive.realDriver t) := by
            have hWc := ha_reg.2.1.comp continuous_real_toNNReal
            have hW0c : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using ha_reg.2.2.1
            have hη := InteractingSLE.GB7a.isLoewnerTraceLT_of_agree ha_reg.1.1 (ENNReal.coe_toNNReal ha_ntop).le
              (U := a.toDrive.realDriver) fun _ _ _ => rfl
            have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (t : ℝ)) :=
              ha_reg.1.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
                (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans (ENNReal.coe_toNNReal ha_ntop).le
            rw [InteractingSLE.TraceClose.fwdHull_eq_fillH_of_isLoewnerTraceLT hη hWc hW0c (NNReal.coe_pos.2 ht_pos) hηc]
            have hZc : IsCompact ((fun r : ℝ => a.η r.toNNReal) '' Icc 0 (t : ℝ)) :=
              isCompact_Icc.image_of_continuousOn hηc
            have hZH : (fun r : ℝ => a.η r.toNNReal) '' Icc 0 (t : ℝ) ⊆ QuantumZipper.Hbar := by
              rintro _ ⟨r, hr, rfl⟩
              exact ha_reg.1.1.2.1 r.toNNReal ((ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans (ENNReal.coe_toNNReal ha_ntop).le)
            intro hmem
            cases s with
            | left =>
              have hxpos : 0 < position w .right i.1 := by simpa [Side.opp, Side.sign] using hpos_opp
              obtain ⟨z, ⟨r, -, rfl⟩, him, hre⟩ := InteractingSLE.Sec7.R6Fd.exists_real_ge_of_mem_closure_fillH hZc hZH hmem
              have hy_ray : realPt (a.η r.toNNReal).re ∈ Side.right.physicalRay :=
                ⟨(a.η r.toNNReal).re, by show 0 < (1 : ℝ) * (a.η r.toNNReal).re; linarith, rfl⟩
              have hy_tr : realPt (a.η r.toNNReal).re ∈ a.path.trace := by
                have hz_eq : ((a.η r.toNNReal).re : ℂ) = a.η r.toNNReal := Complex.ext rfl (by simp [him])
                show pt ((a.η r.toNNReal).re : ℂ) ∈ a.path.trace
                rw [hz_eq]; exact N4_5Q.mem_finiteTrace ha_reg.1 r.toNNReal
              exact Set.disjoint_left.1 ha_reg.2.2.2.2.1 hy_tr hy_ray
            | right =>
              have hxneg : position w .left i.1 < 0 := by have : 0 < (-1 : ℝ) * position w .left i.1 := hpos_opp; linarith
              obtain ⟨z, ⟨r, -, rfl⟩, him, hre⟩ := InteractingSLE.Sec7.R6Fd.exists_real_le_of_mem_closure_fillH hZc hZH hmem
              have hy_ray : realPt (a.η r.toNNReal).re ∈ Side.left.physicalRay :=
                ⟨(a.η r.toNNReal).re, by show 0 < (-1 : ℝ) * (a.η r.toNNReal).re; linarith, rfl⟩
              have hy_tr : realPt (a.η r.toNNReal).re ∈ a.path.trace := by
                have hz_eq : ((a.η r.toNNReal).re : ℂ) = a.η r.toNNReal := Complex.ext rfl (by simp [him])
                show pt ((a.η r.toNNReal).re : ℂ) ∈ a.path.trace
                rw [hz_eq]; exact N4_5Q.mem_finiteTrace ha_reg.1 r.toNNReal
              exact Set.disjoint_left.1 ha_reg.2.2.2.2.1 hy_tr hy_ray
          -- `Aux10.exists_isForwardSol_of_notMem_closure` gives a forward solution through `t`, contradicting `hpa0`!
          have hWc := ha_reg.2.1.comp continuous_real_toNNReal
          have hW0c : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using ha_reg.2.2.1
          obtain ⟨u, hu⟩ := InteractingSLE.Aux10.exists_isForwardSol_of_notMem_closure
            hWc hW0c t.coe_nonneg hwi0 hnot_cl
          have hpos_ne : position (a.reword w t) s.opp i.1 ≠ 0 := by
            cases s with
            | left =>
              have hxpos : 0 < w.xR i := by
                have hwi : position w .right i.1 = w.xR i := by
                  simp [position, Word.xR, Word.atSide, Side.select, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
                rw [← hwi]; simpa [Side.opp, Side.sign] using hpos_opp
              have hwi : position w .right i.1 = w.xR i := by
                simp [position, Word.xR, Word.atSide, Side.select, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
              have hgt := rightImg_gt_of_isForwardSol hWc hW0c t.coe_nonneg hxpos (hwi ▸ hu)
              simp only [position, Stage.reword, Word.atSide, Side.select, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by simpa using i.2), Option.getD_some, List.getElem_ofFn, sub_ne_zero]
              rw [ha_reg.2.2.2.2.2.2.2.2 i]; exact (by simpa [Drive.realDriver] using hgt.ne')
            | right =>
              have hxneg : w.xL i < 0 := by
                have hwi : position w .left i.1 = w.xL i := by
                  simp [position, Word.xL, Word.atSide, Side.select, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
                rw [← hwi]; have : 0 < (-1 : ℝ) * position w .left i.1 := hpos_opp; linarith
              have hwi : position w .left i.1 = w.xL i := by
                simp [position, Word.xL, Word.atSide, Side.select, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
              have hu_neg : QuantumZipper.IsForwardSol (fun r => -a.toDrive.realDriver r) ((-w.xL i : ℝ) : ℂ) t
                  (fun r => InteractingSLE.LP.reflectC (u r)) := by
                have h1 := InteractingSLE.LP.isForwardSol_neg (hwi ▸ hu)
                simpa [InteractingSLE.LP.reflectC] using h1
              have hgt := rightImg_gt_of_isForwardSol hWc.neg (by simp [hW0c]) t.coe_nonneg (neg_pos.2 hxneg) hu_neg
              simp only [position, Stage.reword, Word.atSide, Side.select, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by simpa using i.2), Option.getD_some, List.getElem_ofFn, sub_ne_zero]
              rw [ha_reg.2.2.2.2.2.2.2.1 i]
              have hwt : a.toDrive.realDriver t = a.W t := by simp [Drive.realDriver]
              linarith
          exact hpos_ne hpa0
        subst hs'_eq
        -- Now `s' = s`! Use `hzero_coll` on `a` and `b n` + `AlignAt`!
        obtain ⟨haim, ha_iff⟩ := hzero_coll a w hw_rdy.1 ha_fin ha_reg.2.2.2.1 ha_reg.1 ha_reg.2.1 ha_reg.2.2.1
          ha_reg.2.2.2.2.2.1 ha_reg.2.2.2.2.2.2.1 ha_reg.2.2.2.2.2.2.2.1 ha_reg.2.2.2.2.2.2.2.2
        have hle_a : s.sign * position w s i.1 ≤ s.sign * (a.η t).re := (ha_iff i).1 hpa0
        rcases lt_or_eq_of_le hle_a with hlt_a | heq_a
        · -- Strict `<`: since `s.sign * pos(v n) / d_n → s.sign * pos(w) < s.sign * (a.η t).re`, eventually `≤`!
          have hev_p : ∀ᶠ n in atTop, s.sign * position (v n) s i.1 < (1 - ε n) * (s.sign * (a.η t).re) := by
            have ht1 : Tendsto (fun n => s.sign * position (v n) s i.1) atTop (𝓝 (s.sign * position w s i.1)) :=
              (hmov.2.2.2.2 s i.1).const_mul s.sign
            have ht2 : Tendsto (fun n => (1 - ε n) * (s.sign * (a.η t).re)) atTop (𝓝 (s.sign * (a.η t).re)) := by
              simpa using (tendsto_const_nhds.sub hε).mul_const (s.sign * (a.η t).re)
            exact (ht2.sub ht1).eventually (Ioi_mem_nhds (sub_pos.2 hlt_a)) |>.mono fun n hn => by linarith
          refine hev_p.mono fun n hn => ?_
          obtain ⟨d, hd, hdε, hlife_n, hηW_n, _⟩ := halign n
          have hb_fin : (b n).life < ⊤ := by
            rw [hlife_n]; exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) ha_fin
          obtain ⟨_, hb_iff⟩ := hzero_coll (b n) (v n) (hmov.2.1 n).1 hb_fin (hb_reg n).2.2.2.1 (hb_reg n).1 (hb_reg n).2.1 (hb_reg n).2.2.1
            (hb_reg n).2.2.2.2.2.1 (hb_reg n).2.2.2.2.2.2.1 (hb_reg n).2.2.2.2.2.2.2.1 (hb_reg n).2.2.2.2.2.2.2.2
          have htn_eq : (b n).life.toNNReal = d ^ 2 * t := by
            rw [hlife_n, ENNReal.toNNReal_mul, ENNReal.toNNReal_pow, ENNReal.toNNReal_coe]
          have hη_n : ((b n).η (b n).life.toNNReal).re = (d : ℝ) * (a.η t).re := by
            rw [htn_eq, (hηW_n t (ENNReal.coe_toNNReal ha_ntop).le).1]; simp
          have hpos_tip : 0 < s.sign * (a.η t).re := by
            have hpos_w : 0 < s.sign * position w s i.1 := by
              cases s
              · have := hw_rdy.1.2.1 i
                have hwi : position w .left i.1 = w.xL i := by
                  simp [position, Word.xL, Word.atSide, Side.select, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
                rw [hwi] at hwi0 ⊢; simp [Side.sign]; linarith [lt_of_le_of_ne this hwi0]
              · have := hw_rdy.1.2.2.2 i
                have hwi : position w .right i.1 = w.xR i := by
                  simp [position, Word.xR, Word.atSide, Side.select, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
                rw [hwi] at hwi0 ⊢; simp [Side.sign]; linarith [lt_of_le_of_ne this hwi0.symm]
            linarith
          have hd_ge : 1 - ε n ≤ (d : ℝ) := by linarith [(abs_le.1 hdε).1]
          have hiv : i.1 < ((v n).atSide s).length := (hlen n s).symm ▸ i.2
          have hbi0 : position ((b n).reword (v n) (b n).life.toNNReal) s i.1 = 0 :=
            (hb_iff ⟨i.1, hiv⟩).2 (by rw [hη_n, ← mul_assoc, mul_comm s.sign (d : ℝ), mul_assoc]; nlinarith)
          simp [hbi0, hpa0]
        · -- Equality `s.sign * position w s i.1 = s.sign * (a.η t).re` → `a.path.finish = realPt (position w s i.1)` → `AlignAt`!
          have hre_eq : (a.η t).re = position w s i.1 := by
            have := congrArg (fun r => s.sign * r) heq_a.symm
            simpa only [← mul_assoc, Side.sign_sq, one_mul] using this
          have hfin_eq : a.path.finish = realPt (position w s i.1) := by
            have h1 : a.path.finish = pt (a.η t) := by
              rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated ha_reg.1),
                  N4_3Rep.finish_ofRaw, PathMeasurable.raw_apply, if_pos (PathMeasurable.good_of_generated ha_reg.1),
                  N6_2.fromTime_one]; simp [Stage.endPoint, ha_ntop, t]
            rw [h1]; congr 1; exact Complex.ext hre_eq (by simp [haim])
          refine Eventually.of_forall fun n => ?_
          obtain ⟨d, hd, _, hlife_n, hηW_n, hmatch⟩ := halign n
          have hpos_eq := hmatch s i.1 hwi0 hfin_eq
          have hb_fin : (b n).life < ⊤ := by
            rw [hlife_n]; exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) ha_fin
          obtain ⟨_, hb_iff⟩ := hzero_coll (b n) (v n) (hmov.2.1 n).1 hb_fin (hb_reg n).2.2.2.1 (hb_reg n).1 (hb_reg n).2.1 (hb_reg n).2.2.1
            (hb_reg n).2.2.2.2.2.1 (hb_reg n).2.2.2.2.2.2.1 (hb_reg n).2.2.2.2.2.2.2.1 (hb_reg n).2.2.2.2.2.2.2.2
          have htn_eq : (b n).life.toNNReal = d ^ 2 * t := by
            rw [hlife_n, ENNReal.toNNReal_mul, ENNReal.toNNReal_pow, ENNReal.toNNReal_coe]
          have hη_n : ((b n).η (b n).life.toNNReal).re = (d : ℝ) * (a.η t).re := by
            rw [htn_eq, (hηW_n t (ENNReal.coe_toNNReal ha_ntop).le).1]; simp
          have hiv : i.1 < ((v n).atSide s).length := (hlen n s).symm ▸ i.2
          have hbi0 : position ((b n).reword (v n) (b n).life.toNNReal) s i.1 = 0 :=
            (hb_iff ⟨i.1, hiv⟩).2 (by rw [hpos_eq, hη_n, hre_eq])
          simp [hbi0, hpa0]
  -- Combine finitely many `hzero_ev` over all `s' : Side` and `i : Fin (w.atSide s').length`!
  have hevL : ∀ᶠ n in atTop, ∀ i : Fin w.left.length,
      decide (position ((b n).reword (v n) (b n).life.toNNReal) .left i.1 = 0) =
      decide (position (a.reword w t) .left i.1 = 0) :=
    Filter.eventually_all.2 fun i => hzero_ev .left i
  have hevR : ∀ᶠ n in atTop, ∀ j : Fin w.right.length,
      decide (position ((b n).reword (v n) (b n).life.toNNReal) .right j.1 = 0) =
      decide (position (a.reword w t) .right j.1 = 0) :=
    Filter.eventually_all.2 fun j => hzero_ev .right j
  filter_upwards [hevL, hevR] with n hL hR
  refine Prod.ext (hwt_eq n .left) (Prod.ext (hwt_eq n .right) (Prod.ext ?_ ?_))
  · refine List.ext_getElem (by simp [Stage.reword, hlen n .left]) fun i hi1 hi2 => ?_
    have hiw : i < w.left.length := by simpa [Stage.reword] using hi2
    have h1 := hL ⟨i, hiw⟩
    simpa [position, Word.atSide, Side.select, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa using hi1), List.getElem?_eq_getElem (by simpa using hi2)] using h1
  · refine List.ext_getElem (by simp [Stage.reword, hlen n .right]) fun j hj1 hj2 => ?_
    have hjw : j < w.right.length := by simpa [Stage.reword] using hj2
    have h1 := hR ⟨j, hjw⟩
    simpa [position, Word.atSide, Side.select, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa using hj1), List.getElem?_eq_getElem (by simpa using hj2)] using h1

/-- **Strict swallowing neighborhood lemma**: for a regular finite-lifetime stage `a`, if a nonzero mark
`x₀ = position w d i` is swallowed (`position (a.reword w t) d i = 0`) and is NOT the endpoint
`a.path.finish ≠ realPt x₀`, then there is a neighborhood `(x₀ - δ, x₀ + δ)` of `x₀` whose `rightImg`
is ALSO swallowed at time `t = a.life.toNNReal`! -/
theorem swallowed_nbhd_of_ne_finish {k : ℝ} (hk : ordinary k) {s d : Side} {w : Word}
    {a : Stage} (hw_ord : w.ordered) (ha_gen : a.generated) (ha_W : Continuous a.W) (ha_W0 : a.W 0 = 0)
    (ha_pos : 0 < a.life) (ha_ntop : a.life ≠ ⊤) (ha_disj : Disjoint a.path.trace s.opp.physicalRay)
    (ha_nr : ¬ (a.reword w a.life.toNNReal).ready) (ha_ok : PassWordOK k s (a.reword w a.life.toNNReal))
    (hL : ∀ i : Fin w.left.length, a.toDrive.left w i a.life.toNNReal =
      -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-w.xL i) a.life.toNNReal)
    (hR : ∀ j : Fin w.right.length, a.toDrive.right w j a.life.toNNReal =
      MartChar.RealFlow.rightImg a.toDrive.realDriver (w.xR j) a.life.toNNReal)
    {i : Fin (w.atSide d).length} (hx0 : position w d i.1 ≠ 0)
    (hsw : position (a.reword w a.life.toNNReal) d i.1 = 0)
    (hne_fin : a.path.finish ≠ realPt (position w d i.1)) :
    ∃ δ > 0, ∀ y : ℝ, dist y (position w d i.1) < δ →
      (match d with
       | .left => -MartChar.RealFlow.rightImg (fun v : ℝ => -a.W v.toNNReal) (-y) a.life.toNNReal - a.W a.life.toNNReal = 0
       | .right => MartChar.RealFlow.rightImg (fun v : ℝ => a.W v.toNNReal) y a.life.toNNReal - a.W a.life.toNNReal = 0) := by
  set t := a.life.toNNReal
  have ht_pos : 0 < t := by
    by_contra h0; simp only [not_lt, le_zero_iff] at h0
    exact ha_pos.ne' (by rw [← ENNReal.coe_toNNReal ha_ntop, h0]; rfl)
  have hWc : Continuous a.toDrive.realDriver := ha_W.comp continuous_real_toNNReal
  have hW0c : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using ha_W0
  have hη_lt := InteractingSLE.GB7a.isLoewnerTraceLT_of_agree ha_gen.1 (ENNReal.coe_toNNReal ha_ntop).le
    (U := a.toDrive.realDriver) fun _ _ _ => rfl
  have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (t : ℝ)) :=
    ha_gen.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans (ENNReal.coe_toNNReal ha_ntop).le
  have hB := InteractingSLE.TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη_lt hWc hW0c (NNReal.coe_pos.2 ht_pos) hηc
  have htip : extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv a.toDrive.realDriver t) 0 = a.η t := by
    have ht1 := InteractingSLE.TraceClose.tendsto_fwdMapInv_tip_of_isLoewnerTraceLT hη_lt hWc hW0c (NNReal.coe_pos.2 ht_pos) hηc
    rw [Real.toNNReal_coe] at ht1
    exact extendFrom_eq_of_tendsto_H (by simpa using ht1)
  have hfin_eq : a.path.finish = pt (a.η t) := by
    rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated ha_gen), N4_3Rep.finish_ofRaw,
        PathMeasurable.raw_apply, if_pos (PathMeasurable.good_of_generated ha_gen)]
    simp [Stage.fromTime, Stage.endPoint, ha_ntop, t]
  have hd_eq : d = s := by
    by_contra hne
    have hd_opp : d = s.opp := by cases s <;> cases d <;> simp_all [Side.opp]
    subst hd_opp
    have hpos_opp : 0 < s.opp.sign * position w s.opp i.1 := by
      cases s <;> simp only [Side.opp, Side.sign]
      · have hwi : position w .right i.1 = w.xR i := by
          simp [position, Word.xR, Word.atSide, Side.select, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
        rw [hwi] at hx0 ⊢; linarith [lt_of_le_of_ne (hw_ord.2.2.2 i) hx0.symm]
      · have hwi : position w .left i.1 = w.xL i := by
          simp [position, Word.xL, Word.atSide, Side.select, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
        rw [hwi] at hx0 ⊢; linarith [lt_of_le_of_ne (hw_ord.2.1 i) hx0]
    have hnot_cl : (position w s.opp i.1 : ℂ) ∉ closure (QuantumZipper.fwdHull a.toDrive.realDriver t) := by
      rw [InteractingSLE.TraceClose.fwdHull_eq_fillH_of_isLoewnerTraceLT hη_lt hWc hW0c (NNReal.coe_pos.2 ht_pos) hηc]
      have hZc : IsCompact ((fun r : ℝ => a.η r.toNNReal) '' Icc 0 (t : ℝ)) :=
        isCompact_Icc.image_of_continuousOn hηc
      have hZH : (fun r : ℝ => a.η r.toNNReal) '' Icc 0 (t : ℝ) ⊆ QuantumZipper.Hbar := by
        rintro _ ⟨r, hr, rfl⟩
        exact ha_gen.1.2.1 r.toNNReal ((ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans (ENNReal.coe_toNNReal ha_ntop).le)
      intro hmem
      cases s with
      | left =>
        have hxpos : 0 < position w .right i.1 := by simpa [Side.opp, Side.sign] using hpos_opp
        obtain ⟨z, ⟨r, -, rfl⟩, him, hre⟩ := InteractingSLE.Sec7.R6Fd.exists_real_ge_of_mem_closure_fillH hZc hZH hmem
        have hz_eq : ((a.η r.toNNReal).re : ℂ) = a.η r.toNNReal := Complex.ext rfl (by simp [him])
        have hr_mem : realPt (a.η r.toNNReal).re ∈ a.path.trace := by
          show pt ((a.η r.toNNReal).re : ℂ) ∈ a.path.trace
          rw [hz_eq]; exact N4_5Q.mem_finiteTrace ha_gen r.toNNReal
        have hray : realPt (a.η r.toNNReal).re ∈ Side.right.physicalRay :=
          ⟨(a.η r.toNNReal).re, by show 0 < (1 : ℝ) * (a.η r.toNNReal).re; linarith, rfl⟩
        exact Set.disjoint_left.1 ha_disj hr_mem hray
      | right =>
        have hxneg : position w .left i.1 < 0 := by have : 0 < (-1 : ℝ) * position w .left i.1 := hpos_opp; linarith
        obtain ⟨z, ⟨r, -, rfl⟩, him, hre⟩ := InteractingSLE.Sec7.R6Fd.exists_real_le_of_mem_closure_fillH hZc hZH hmem
        have hz_eq : ((a.η r.toNNReal).re : ℂ) = a.η r.toNNReal := Complex.ext rfl (by simp [him])
        have hr_mem : realPt (a.η r.toNNReal).re ∈ a.path.trace := by
          show pt ((a.η r.toNNReal).re : ℂ) ∈ a.path.trace
          rw [hz_eq]; exact N4_5Q.mem_finiteTrace ha_gen r.toNNReal
        have hray : realPt (a.η r.toNNReal).re ∈ Side.left.physicalRay :=
          ⟨(a.η r.toNNReal).re, by show 0 < (-1 : ℝ) * (a.η r.toNNReal).re; linarith, rfl⟩
        exact Set.disjoint_left.1 ha_disj hr_mem hray
    cases s with
    | left =>
      have hwi : position w .right i.1 = w.xR i := by
        simp [position, Word.xR, Word.atSide, Side.select, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
      have hxpos : 0 < w.xR i := by rw [← hwi]; simpa [Side.opp, Side.sign] using hpos_opp
      have hri : MartChar.RealFlow.rightImg a.toDrive.realDriver (w.xR i) t = a.toDrive.realDriver t := by
        have := hsw; simp only [position, Stage.reword, Word.atSide, Side.select, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simpa using i.2), Option.getD_some, List.getElem_ofFn, sub_eq_zero] at this
        rw [hR i] at this; simpa [Drive.realDriver] using this
      exact hnot_cl (hwi ▸ mem_closure_fwdHull_of_rightImg_eq hWc hW0c t.coe_nonneg hxpos hri)
    | right =>
      have hwi : position w .left i.1 = w.xL i := by
        simp [position, Word.xL, Word.atSide, Side.select, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
      have hxneg : w.xL i < 0 := by rw [← hwi]; have : 0 < (-1 : ℝ) * position w .left i.1 := hpos_opp; linarith
      have hri : MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-w.xL i) t = -a.toDrive.realDriver t := by
        have := hsw; simp only [position, Stage.reword, Word.atSide, Side.select, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simpa using i.2), Option.getD_some, List.getElem_ofFn, sub_eq_zero] at this
        rw [hL i] at this; have hwt : a.toDrive.realDriver t = a.W t := by simp [Drive.realDriver]; linarith
      have hmem_ref := mem_closure_fwdHull_of_rightImg_eq hWc.neg (by simp [hW0c]) t.coe_nonneg
        (neg_pos.2 hxneg) hri
      exact hnot_cl (hwi ▸ mem_closure_fwdHull_of_reflect hmem_ref)
  subst hd_eq
  cases s with
  | right =>
    have hwi : position w .right i.1 = w.xR i := by
      simp [position, Word.xR, Word.atSide, Side.select, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
    have hri_i : MartChar.RealFlow.rightImg a.toDrive.realDriver (w.xR i) t = a.toDrive.realDriver t := by
      have := hsw; simp only [position, Stage.reword, Word.atSide, Side.select, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simpa using i.2), Option.getD_some, List.getElem_ofFn, sub_eq_zero] at this
      rw [hR i] at this; simpa [Drive.realDriver] using this
    have hri0 : MartChar.RealFlow.rightImg a.toDrive.realDriver 0 t = a.toDrive.realDriver t :=
      le_antisymm ((MartChar.RealFlow.rightImg_mono_index hWc t.coe_nonneg (hw_ord.2.2.2 i)).trans hri_i.le)
        (MartChar.RealFlow.le_rightImg hWc 0 t.coe_nonneg)
    have hrt := InteractingSLE.Restart.FlowStopIdentLL.real_tip_of_rightImg_eq hWc hW0c t.coe_nonneg hB htip hri0
    have hle : w.xR i ≤ (a.η t).re :=
      (InteractingSLE.Restart.FlowStopIdentLL.rightImg_eq_iff_of_zero_collision hWc hW0c t.coe_nonneg hB htip hri0 (w.xR i)).1 hri_i
    have hlt : w.xR i < (a.η t).re := lt_of_le_of_ne hle fun heq => hne_fin <| by
      rw [hfin_eq, hwi, heq]; exact congrArg pt (Complex.ext rfl hrt.1)
    refine ⟨(a.η t).re - w.xR i, sub_pos.2 hlt, fun y hy => ?_⟩
    rw [hwi, Real.dist_eq] at hy
    have hylt : y ≤ (a.η t).re := by linarith [(abs_lt.1 hy).2]
    have hri_y := (InteractingSLE.Restart.FlowStopIdentLL.rightImg_eq_iff_of_zero_collision hWc hW0c t.coe_nonneg hB htip hri0 y).2 hylt
    simpa [Drive.realDriver] using sub_eq_zero.2 hri_y
  | left =>
    have hη_ref := InteractingSLE.LP.isGeneratingTrace_reflect ha_gen.1
    have hηL := InteractingSLE.GB7a.isLoewnerTraceLT_of_agree hη_ref (ENNReal.coe_toNNReal ha_ntop).le
      (U := fun r => -a.toDrive.realDriver r) fun _ _ _ => rfl
    have hηcL : ContinuousOn (fun r : ℝ => InteractingSLE.LP.reflectC (a.η r.toNNReal)) (Icc 0 (t : ℝ)) :=
      (continuous_neg.comp continuous_conj).continuousOn.comp hηc (mapsTo_univ _ _)
    have hBL := InteractingSLE.TraceClose.hasBdryLimits_of_isLoewnerTraceLT hηL hWc.neg (by simp [hW0c]) (NNReal.coe_pos.2 ht_pos) hηcL
    have htipL : extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv (fun r => -a.toDrive.realDriver r) t) 0 =
        InteractingSLE.LP.reflectC (a.η t) := by
      have ht1 := InteractingSLE.TraceClose.tendsto_fwdMapInv_tip_of_isLoewnerTraceLT hηL hWc.neg (by simp [hW0c]) (NNReal.coe_pos.2 ht_pos) hηcL
      rw [Real.toNNReal_coe] at ht1
      exact extendFrom_eq_of_tendsto_H (by simpa using ht1)
    have hwi : position w .left i.1 = w.xL i := by
      simp [position, Word.xL, Word.atSide, Side.select, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
    have hri_i : MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-w.xL i) t = -a.toDrive.realDriver t := by
      have := hsw; simp only [position, Stage.reword, Word.atSide, Side.select, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simpa using i.2), Option.getD_some, List.getElem_ofFn, sub_eq_zero] at this
      rw [hL i] at this; have hwt : a.toDrive.realDriver t = a.W t := by simp [Drive.realDriver]; linarith
    have hri0 : MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) 0 t = -a.toDrive.realDriver t :=
      le_antisymm ((MartChar.RealFlow.rightImg_mono_index hWc.neg t.coe_nonneg (neg_nonneg.2 (hw_ord.2.1 i))).trans hri_i.le)
        (MartChar.RealFlow.le_rightImg hWc.neg 0 t.coe_nonneg)
    have hrt := InteractingSLE.Restart.FlowStopIdentLL.real_tip_of_rightImg_eq hWc.neg (by simp [hW0c]) t.coe_nonneg hBL htipL hri0
    have hle : -w.xL i ≤ -(a.η t).re := by
      simpa [InteractingSLE.LP.reflectC] using
        (InteractingSLE.Restart.FlowStopIdentLL.rightImg_eq_iff_of_zero_collision hWc.neg (by simp [hW0c]) t.coe_nonneg hBL htipL hri0 (-w.xL i)).1 hri_i
    have hlt : (a.η t).re < w.xL i := lt_of_le_of_ne (by linarith) fun heq => hne_fin <| by
      rw [hfin_eq, hwi, ← heq]; exact congrArg pt (Complex.ext rfl (by simpa [InteractingSLE.LP.reflectC] using hrt.1))
    refine ⟨w.xL i - (a.η t).re, sub_pos.2 hlt, fun y hy => ?_⟩
    rw [hwi, Real.dist_eq] at hy
    have hyle : -y ≤ -(a.η t).re := by linarith [(abs_lt.1 hy).1]
    have hri_y := (InteractingSLE.Restart.FlowStopIdentLL.rightImg_eq_iff_of_zero_collision hWc.neg (by simp [hW0c]) t.coe_nonneg hBL htipL hri0 (-y)).2 (by simpa [InteractingSLE.LP.reflectC] using hyle)
    have hwt : a.toDrive.realDriver t = a.W t := by simp [Drive.realDriver]
    have : MartChar.RealFlow.rightImg (fun v : ℝ => -a.W v.toNNReal) (-y) t = -a.W t := by simpa [Drive.realDriver, hwt] using hri_y
    linarith

/-! ### 3. `Wall.scale` and positive dilation invariance of `Pass.downArc` -/

/-- Rescale a wall's step positions by `a⁻¹` (`a > 0`), corresponding to composing the chart with `dilation a`. -/
def wallScale (a : ℝ) (u : Wall) : Wall :=
  ⟨u.bottom, u.steps.map fun m => (a⁻¹ * m.1, m.2)⟩

theorem wallScale_valid {a : ℝ} (ha : 0 < a) {u : Wall} (hu : u.valid) : (wallScale a u).valid := by
  refine ⟨fun {i j} hij => ?_, fun i => ?_⟩
  · simp only [wallScale, Wall.pos, List.get_eq_getElem, List.getElem_map]
    exact mul_lt_mul_of_pos_left (hu.1 hij) (inv_pos.2 ha)
  · simp only [wallScale, Wall.pos, List.get_eq_getElem, List.getElem_map]
    exact mul_pos (inv_pos.2 ha) (hu.2 ⟨i.1, by simpa [wallScale] using i.2⟩)

theorem wallScale_val {a : ℝ} (ha : 0 < a) (u : Wall) (r : ℝ) :
    (wallScale a u).val r = u.val (a * r) := by
  unfold Wall.val wallScale
  congr 1
  have hlen : (u.steps.map fun m : ℝ × ℝ => (a⁻¹ * m.1, m.2)).length = u.steps.length := List.length_map _
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun i => ?_
  have hget : ((u.steps.map fun m : ℝ × ℝ => (a⁻¹ * m.1, m.2)).get i) =
      (a⁻¹ * u.pos (Fin.cast hlen i), u.diff (Fin.cast hlen i)) := by
    simp [Wall.pos, Wall.diff, List.get_eq_getElem]
  have hiff : a⁻¹ * u.pos (Fin.cast hlen i) ≤ r ↔ u.pos (Fin.cast hlen i) ≤ a * r := by
    rw [inv_mul_le_iff₀ ha]
  simp only [Wall.pos, Wall.diff, hget, hiff]

theorem wallScale_flip {a : ℝ} (ha : 0 < a) (u : Wall) :
    (wallScale a u).flip = wallScale a⁻¹ u.flip := by
  unfold Wall.flip Wall.change Wall.reverse wallScale Wall.top
  refine congrArg₂ Wall.mk ?_ ?_
  · congr 1; congr 1
    have hlen : (u.steps.map fun m : ℝ × ℝ => (a⁻¹ * m.1, m.2)).length = u.steps.length := List.length_map _
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun i => ?_
    simp [Wall.diff, List.get_eq_getElem]
  · simp only [List.map_reverse, List.map_map]
    congr 1; funext m; simp [Function.comp_def, mul_inv_rev, inv_inv, mul_comm]

theorem passWord_wallScale_inv {k a : ℝ} (ha : 0 < a) (s : Side) (u : Wall) :
    passWord k s (wallScale a⁻¹ u) = N61_1.wdil a (passWord k s u) := by
  unfold passWord N61_1.wdil Wall.marks Wall.change wallScale
  cases s <;> (simp only [Side.select, List.map_cons, List.map_map, mul_zero, inv_inv];
    congr 1; congr 1; congr 1; funext m; simp [Function.comp_def]; ring)

/-- Exact cancellation: `(f ∘ dilation a ∘ exchange) ∘ dilation a = f ∘ exchange` on `Sph` for `a ≠ 0`! -/
theorem dilation_exchange_cancel {a : ℝ} (ha : a ≠ 0) (f : SphereMap) (z : Sph) :
    f (dilation a (exchange (dilation a z))) = f (exchange z) := by
  congr 1
  induction z using OnePoint.rec with
  | infty => simp [dilation, exchange]
  | coe w =>
    by_cases hw : w = 0
    · subst hw; simp [dilation, exchange]
    · have haw : (a : ℂ) * w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 ha) hw
      simp only [dilation, exchange, OnePoint.map_coe, haw, hw, ↓reduceIte]
      congr 1; field_simp [Complex.ofReal_ne_zero.2 ha, hw]

/-! ### 4. Polish Sigma-type metric space over a finite pattern index -/

/-- Discrete-pattern Sigma wrapper `SigmaState X` over a finite index type `ι` with Polish fibers `X i`. -/
structure SigmaState {ι : Type} (X : ι → Type) where
  idx : ι
  val : X idx

namespace SigmaState

variable {ι : Type} [DecidableEq ι] {X : ι → Type} [∀ i, MetricSpace (X i)]

instance : Dist (SigmaState X) where
  dist p q := if h : p.idx = q.idx then min 1 (dist (h ▸ p.val) q.val) else 1

theorem dist_eq_of_eq {p q : SigmaState X} (h : p.idx = q.idx) :
    dist p q = min 1 (dist (h ▸ p.val) q.val) := dif_pos h

theorem dist_eq_of_ne {p q : SigmaState X} (h : p.idx ≠ q.idx) :
    dist p q = 1 := dif_neg h

instance : MetricSpace (SigmaState X) where
  dist_self p := by simp [dist]
  dist_comm p q := by
    by_cases h : p.idx = q.idx
    · subst h; simp [dist, dist_comm]
    · have h' : q.idx ≠ p.idx := Ne.symm h
      simp [dist, h, h']
  dist_triangle p q r := by
    by_cases hpq : p.idx = q.idx
    · by_cases hqr : q.idx = r.idx
      · cases p with | mk ip vp =>
        cases q with | mk iq vq =>
        cases r with | mk ir vr =>
        dsimp only at hpq hqr; subst hpq; subst hqr
        simp only [dist, ↓reduceDIte]
        have h1 := min_le_left (1 : ℝ) (dist vp vq)
        have h2 := min_le_right (1 : ℝ) (dist vp vq)
        have h3 := min_le_left (1 : ℝ) (dist vq vr)
        have h4 := min_le_right (1 : ℝ) (dist vq vr)
        rcases le_total 1 (dist vp vq) with hA | hA
        · rw [min_eq_left hA]; linarith [min_le_left (1 : ℝ) (dist vp vr), dist_nonneg (x := vq) (y := vr),
            le_min (zero_le_one (α := ℝ)) (dist_nonneg (x := vq) (y := vr))]
        · rcases le_total 1 (dist vq vr) with hB | hB
          · rw [min_eq_left hB]; linarith [min_le_left (1 : ℝ) (dist vp vr),
              le_min (zero_le_one (α := ℝ)) (dist_nonneg (x := vp) (y := vq))]
          · rw [min_eq_right hA, min_eq_right hB]
            exact (min_le_right 1 _).trans (dist_triangle vp vq vr)
      · have hpr : p.idx ≠ r.idx := by rw [hpq]; exact hqr
        simp only [dist, hpq, hqr, hpr, ↓reduceDIte]
        have hnn : 0 ≤ min 1 (dist (hpq ▸ p.val) q.val) := le_min zero_le_one dist_nonneg
        linarith
    · simp only [dist, hpq, ↓reduceDIte]
      have hnn : 0 ≤ dist q r := by
        by_cases hqr : q.idx = r.idx
        · rw [dist_eq_of_eq hqr]; exact le_min zero_le_one dist_nonneg
        · rw [dist_eq_of_ne hqr]; exact zero_le_one
      have hle1 : dist p r ≤ 1 := by
        by_cases hpr : p.idx = r.idx
        · rw [dist_eq_of_eq hpr]; exact min_le_left _ _
        · rw [dist_eq_of_ne hpr]
      linarith
  eq_of_dist_eq_zero {p q} h := by
    by_cases hij : p.idx = q.idx
    · cases p with | mk ip vp =>
      cases q with | mk iq vq =>
      dsimp only at hij; subst hij
      simp only [dist, ↓reduceDIte] at h
      have hd0 : dist vp vq = 0 := by
        rcases min_cases (1 : ℝ) (dist vp vq) with ⟨hm, _⟩ | ⟨hm, _⟩
        · linarith
        · linarith
      rw [eq_of_dist_eq_zero hd0]
    · simp [dist, hij] at h

theorem tendsto_iff {u : ℕ → SigmaState X} {p : SigmaState X} :
    Tendsto u atTop (𝓝 p) ↔
      (∀ᶠ n in atTop, (u n).idx = p.idx) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∃ h : (u n).idx = p.idx, dist (h ▸ (u n).val) p.val < ε := by
  constructor
  · intro ht
    have hev1 : ∀ᶠ n in atTop, dist (u n) p < 1 := (Metric.tendsto_atTop.1 ht 1 one_pos) |> fun ⟨N, hN⟩ =>
      eventually_atTop.2 ⟨N, hN⟩
    have hidx : ∀ᶠ n in atTop, (u n).idx = p.idx := hev1.mono fun n hn => by
      by_contra hne; rw [dist_eq_of_ne hne] at hn; exact lt_irrefl 1 hn
    refine ⟨hidx, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht (min ε 1) (lt_min hε one_pos)
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    have hlt := hN n hn
    have hlt1 : dist (u n) p < 1 := hlt.trans_le (min_le_right ε 1)
    have hi : (u n).idx = p.idx := by by_contra hne; rw [dist_eq_of_ne hne] at hlt1; exact lt_irrefl 1 hlt1
    refine ⟨hi, ?_⟩
    rw [dist_eq_of_eq hi] at hlt hlt1
    have hle1 : dist (hi ▸ (u n).val) p.val < 1 := by
      rcases lt_or_ge (dist (hi ▸ (u n).val) p.val) 1 with h | h
      · exact h
      · rw [min_eq_left h] at hlt1; exact absurd hlt1 (lt_irrefl 1)
    rw [min_eq_right hle1.le] at hlt
    exact hlt.trans_le (min_le_left ε 1)
  · rintro ⟨_, hdist⟩
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hdist ε hε)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hi, hlt⟩ := hN n hn
    rw [dist_eq_of_eq hi]; exact (min_le_right 1 _).trans_lt hlt

instance [∀ i, CompleteSpace (X i)] : CompleteSpace (SigmaState X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.1 hu 1 one_pos
  set i₀ := (u N₀).idx
  have hidx_const : ∀ n ≥ N₀, (u n).idx = i₀ := fun n hn => by
    have hlt := hN₀ n hn N₀ le_rfl
    by_contra hne; rw [dist_eq_of_ne hne] at hlt; exact lt_irrefl 1 hlt
  let v : ℕ → X i₀ := fun n => if h : (u (n + N₀)).idx = i₀ then h ▸ (u (n + N₀)).val else (u N₀).val
  have hv_cauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 hu (min ε 1) (lt_min hε one_pos)
    refine ⟨N₁, fun m hm n hn => ?_⟩
    have hm' : m + N₀ ≥ N₀ := Nat.le_add_left _ _
    have hn' : n + N₀ ≥ N₀ := Nat.le_add_left _ _
    have hm1 : m + N₀ ≥ N₁ := hm.trans (Nat.le_add_right _ _)
    have hn1 : n + N₀ ≥ N₁ := hn.trans (Nat.le_add_right _ _)
    have hlt := hN₁ (m + N₀) hm1 (n + N₀) hn1
    have hmi := hidx_const (m + N₀) hm'
    have hni := hidx_const (n + N₀) hn'
    have hmn : (u (m + N₀)).idx = (u (n + N₀)).idx := hmi.trans hni.symm
    rw [dist_eq_of_eq hmn] at hlt
    have hd_lt1 : dist (hmn ▸ (u (m + N₀)).val) (u (n + N₀)).val < 1 := by
      by_contra hge; push_neg at hge; rw [min_eq_left hge] at hlt
      exact lt_irrefl 1 (hlt.trans_le (min_le_right ε 1))
    rw [min_eq_right hd_lt1.le] at hlt
    have hv_eq : dist (v m) (v n) = dist (hmn ▸ (u (m + N₀)).val) (u (n + N₀)).val := by
      dsimp only [v]; rw [dif_pos hmi, dif_pos hni]
      cases hmi; cases hni; rfl
    rw [hv_eq]; exact hlt.trans_le (min_le_left ε 1)
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  refine ⟨⟨i₀, x₀⟩, tendsto_iff.2 ⟨eventually_atTop.2 ⟨N₀, hidx_const⟩, fun ε hε => ?_⟩⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hx₀ ε hε
  refine eventually_atTop.2 ⟨N₁ + N₀, fun n hn => ?_⟩
  have hn0 : n ≥ N₀ := (Nat.le_add_left N₀ N₁).trans hn
  have hni := hidx_const n hn0
  refine ⟨hni, ?_⟩
  have h1 := hN₁ (n - N₀) (by omega)
  have hsub : n - N₀ + N₀ = n := Nat.sub_add_cancel hn0
  dsimp only [v] at h1
  simpa only [hsub, dif_pos hni] using h1

instance [Countable ι] [∀ i, TopologicalSpace.SeparableSpace (X i)] :
    TopologicalSpace.SeparableSpace (SigmaState X) := by
  have hd : ∀ i : ι, ∃ s : Set (X i), s.Countable ∧ Dense s := fun i =>
    TopologicalSpace.exists_countable_dense (X i)
  choose S hSc hSd using hd
  refine ⟨⋃ i : ι, (fun x => (⟨i, x⟩ : SigmaState X)) '' S i,
    Set.countable_iUnion fun i => (hSc i).image _, ?_⟩
  rw [Metric.dense_iff]; intro p r hr
  obtain ⟨x, hxB, hxS⟩ := Metric.dense_iff.1 (hSd p.idx) p.val r hr
  refine ⟨⟨p.idx, x⟩, ?_, mem_iUnion.2 ⟨p.idx, ⟨x, hxS, rfl⟩⟩⟩
  rw [Metric.mem_ball, dist_eq_of_eq rfl]
  exact (min_le_right 1 _).trans_lt (Metric.mem_ball.1 hxB)

instance [Countable ι] [∀ i, CompleteSpace (X i)] [∀ i, TopologicalSpace.SeparableSpace (X i)] :
    PolishSpace (SigmaState X) := inferInstance

end SigmaState

/-! ### 5. Canonical 3-point-normalized terminal strip chart & remaining wall -/

/-- Countable dense enumeration of `ℚ` on `ℝ` for Borel preimage reading on `K = closure half`. -/
def qR (m : ℕ) : ℝ :=
  ((Encodable.decode (α := ℚ) m |>.getD 0 : ℚ) : ℝ)

theorem exists_qR_near (x : ℝ) {r : ℝ} (hr : 0 < r) : ∃ m : ℕ, |qR m - x| < r := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + r by linarith)
  refine ⟨Encodable.encode q, ?_⟩
  simp only [qR, Encodable.encodek, Option.getD_some]
  rw [abs_of_pos (by linarith)]; linarith

/-- Borel-measurable real-line preimage `realInvOf g target : ℝ` solving `g (realPt y) = target`
from a chart code `g : C(K, Sph)`! -/
def realInvOf (target : Sph) (g : C(N42_1ChartRead.K, Sph)) : ℝ :=
  let pick : ℕ → ℕ := fun n =>
    sInf {m : ℕ | dist (g ⟨realPt (qR m), N4_5J.realPt_mem_closure _⟩) target < 1 / ((n : ℝ) + 1)}
  limUnder atTop fun n => qR (pick n)

theorem measurable_realInvOf (target : Sph) : Measurable (realInvOf target) := by
  have hpick : ∀ n : ℕ, Measurable fun g : C(N42_1ChartRead.K, Sph) =>
      sInf {m : ℕ | dist (g ⟨realPt (qR m), N4_5J.realPt_mem_closure _⟩) target < 1 / ((n : ℝ) + 1)} := fun n => by
    refine measurable_to_countable fun k => ?_
    have hpred : ∀ m : ℕ, MeasurableSet {g : C(N42_1ChartRead.K, Sph) |
        dist (g ⟨realPt (qR m), N4_5J.realPt_mem_closure _⟩) target < 1 / ((n : ℝ) + 1)} := fun m =>
      (isOpen_Iio.preimage ((ContinuousMap.continuous_eval_const _).dist continuous_const)).measurableSet
    by_cases hk0 : k = 0
    · subst hk0
      have heq : {g : C(N42_1ChartRead.K, Sph) | sInf _ = 0} =
          {g | dist (g ⟨realPt (qR 0), N4_5J.realPt_mem_closure _⟩) target < 1 / ((n : ℝ) + 1)} ∪
          ⋂ m, {g | ¬ dist (g ⟨realPt (qR m), N4_5J.realPt_mem_closure _⟩) target < 1 / ((n : ℝ) + 1)} := by
        ext g; simp only [mem_setOf_eq, mem_union, mem_iInter]
        by_cases hne : {m : ℕ | dist (g ⟨realPt (qR m), N4_5J.realPt_mem_closure _⟩) target < 1 / ((n : ℝ) + 1)}.Nonempty
        · constructor
          · intro h0; left; exact h0 ▸ Nat.sInf_mem hne
          · rintro (h0 | hall)
            · exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
            · obtain ⟨m, hm⟩ := hne; exact (hall m hm).elim
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          simp [hne]; intro m hm; have : m ∈ (∅ : Set ℕ) := hne ▸ hm; exact this
      rw [heq]; exact (hpred 0).union (MeasurableSet.iInter fun m => (hpred m).compl)
    · have heq : {g : C(N42_1ChartRead.K, Sph) | sInf _ = k} =
          {g | dist (g ⟨realPt (qR k), N4_5J.realPt_mem_closure _⟩) target < 1 / ((n : ℝ) + 1)} ∩
          ⋂ j ∈ Finset.range k, {g | ¬ dist (g ⟨realPt (qR j), N4_5J.realPt_mem_closure _⟩) target < 1 / ((n : ℝ) + 1)} := by
        ext g; simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, Finset.mem_range]
        constructor
        · intro hk_eq
          have hne : {m : ℕ | dist (g ⟨realPt (qR m), N4_5J.realPt_mem_closure _⟩) target < 1 / ((n : ℝ) + 1)}.Nonempty := by
            by_contra h; rw [Set.not_nonempty_iff_eq_empty.1 h] at hk_eq; simp at hk_eq; exact hk0 hk_eq.symm
          refine ⟨hk_eq ▸ Nat.sInf_mem hne, fun j hj hlt => by have := Nat.sInf_le hlt; omega⟩
        · rintro ⟨hk_t, hlt_f⟩
          refine le_antisymm (Nat.sInf_le hk_t) ?_
          by_contra hlt; push_neg at hlt
          exact hlt_f _ hlt (Nat.sInf_mem (⟨k, hk_t⟩ : Set.Nonempty _))
      rw [heq]; exact (hpred k).inter (MeasurableSet.biInter (Finset.countable_toSet _) fun j _ => (hpred j).compl)
  exact (StronglyMeasurable.limUnder fun n => (measurable_from_top.comp (hpick n)).stronglyMeasurable).measurable

theorem measurable_realInvOf_realPt :
    Measurable fun p : ℝ × C(N42_1ChartRead.K, Sph) => realInvOf (realPt p.1) p.2 := by
  have hpick : ∀ n : ℕ, Measurable fun p : ℝ × C(N42_1ChartRead.K, Sph) =>
      sInf {m : ℕ | dist (p.2 ⟨realPt (qR m), N4_5J.realPt_mem_closure _⟩) (realPt p.1) < 1 / ((n : ℝ) + 1)} := fun n => by
    refine measurable_to_countable fun k => ?_
    have hpred : ∀ m : ℕ, MeasurableSet {p : ℝ × C(N42_1ChartRead.K, Sph) |
        dist (p.2 ⟨realPt (qR m), N4_5J.realPt_mem_closure _⟩) (realPt p.1) < 1 / ((n : ℝ) + 1)} := fun m =>
      measurableSet_lt (continuous_dist.measurable.comp
        (((ContinuousMap.continuous_eval_const ⟨realPt (qR m), N4_5J.realPt_mem_closure _⟩).measurable.comp measurable_snd).prodMk
          ((N1_1.continuous_pt.comp Complex.continuous_ofReal).measurable.comp measurable_fst))) measurable_const
    by_cases hk0 : k = 0
    · subst hk0
      have heq : {p : ℝ × C(N42_1ChartRead.K, Sph) | sInf _ = 0} =
          {p | dist (p.2 ⟨realPt (qR 0), N4_5J.realPt_mem_closure _⟩) (realPt p.1) < 1 / ((n : ℝ) + 1)} ∪
          ⋂ m, {p | ¬ dist (p.2 ⟨realPt (qR m), N4_5J.realPt_mem_closure _⟩) (realPt p.1) < 1 / ((n : ℝ) + 1)} := by
        ext p; simp only [mem_setOf_eq, mem_union, mem_iInter]
        constructor
        · intro h
          by_cases hne : {m : ℕ | dist (p.2 ⟨realPt (qR m), N4_5J.realPt_mem_closure _⟩) (realPt p.1) < 1 / ((n : ℝ) + 1)}.Nonempty
          · left; have := Nat.sInf_mem hne; rwa [h] at this
          · right; intro m hm; exact hne ⟨m, hm⟩
        · rintro (h0 | hempty)
          · exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
          · have : {m : ℕ | dist (p.2 ⟨realPt (qR m), N4_5J.realPt_mem_closure _⟩) (realPt p.1) < 1 / ((n : ℝ) + 1)} = ∅ := by
              ext m; simp [hempty m]
            rw [this, Nat.sInf_empty]
      rw [heq]; exact (hpred 0).union (MeasurableSet.iInter fun m => (hpred m).compl)
    · have heq : {p : ℝ × C(N42_1ChartRead.K, Sph) | sInf _ = k} =
          {p | dist (p.2 ⟨realPt (qR k), N4_5J.realPt_mem_closure _⟩) (realPt p.1) < 1 / ((n : ℝ) + 1)} ∩
          ⋂ m < k, {p | ¬ dist (p.2 ⟨realPt (qR m), N4_5J.realPt_mem_closure _⟩) (realPt p.1) < 1 / ((n : ℝ) + 1)} := by
        ext p; simp only [mem_setOf_eq, mem_inter_iff, mem_iInter]
        constructor
        · intro h
          have hne : {m : ℕ | dist (p.2 ⟨realPt (qR m), N4_5J.realPt_mem_closure _⟩) (realPt p.1) < 1 / ((n : ℝ) + 1)}.Nonempty := by
            by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
            rw [hempty, Nat.sInf_empty] at h; exact hk0 h.symm
          refine ⟨by have := Nat.sInf_mem hne; rwa [h] at this, fun m hm hpm => ?_⟩
          have hle : k ≤ m := h ▸ Nat.sInf_le hpm
          omega
        · rintro ⟨hk, hlt⟩
          refine le_antisymm (Nat.sInf_le hk) ?_
          by_contra hlt_k; push_neg at hlt_k
          exact hlt _ hlt_k (Nat.sInf_mem ⟨k, hk⟩)
      rw [heq]
      exact (hpred k).inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (hpred m).compl)
  exact (StronglyMeasurable.limUnder fun n => (measurable_from_top.comp (hpick n)).stronglyMeasurable).measurable

theorem realInvOf_eq {g : C(N42_1ChartRead.K, Sph)} {target : Sph} {x₀ : ℝ}
    (huniq : ∀ z : N42_1ChartRead.K, g z = target → z = ⟨realPt x₀, N4_5J.realPt_mem_closure _⟩)
    (hg : g ⟨realPt x₀, N4_5J.realPt_mem_closure _⟩ = target) :
    realInvOf target g = x₀ := by
  have hne : ∀ n : ℕ, {m : ℕ | dist (g ⟨realPt (qR m), N4_5J.realPt_mem_closure _⟩) target < 1 / ((n : ℝ) + 1)}.Nonempty := fun n => by
    have hc : Continuous (fun x : ℝ => g ⟨realPt x, N4_5J.realPt_mem_closure _⟩) :=
      g.continuous.comp ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).subtype_mk _)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
      ((hc.tendsto x₀) (hg ▸ Metric.ball_mem_nhds _ (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)))
    obtain ⟨m, hm⟩ := exists_qR_near x₀ hr
    exact ⟨m, by simpa [Metric.mem_ball, Real.dist_eq] using hball (by rwa [Real.dist_eq])⟩
  let pick : ℕ → ℕ := fun n =>
    sInf {m : ℕ | dist (g ⟨realPt (qR m), N4_5J.realPt_mem_closure _⟩) target < 1 / ((n : ℝ) + 1)}
  have htend_sph : Tendsto (fun n => g ⟨realPt (qR (pick n)), N4_5J.realPt_mem_closure _⟩) atTop (𝓝 target) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    have hm : dist (g ⟨realPt (qR (pick n)), N4_5J.realPt_mem_closure _⟩) target < 1 / ((n : ℝ) + 1) := Nat.sInf_mem (hne n)
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    linarith
  have htend_K : Tendsto (fun n => (⟨realPt (qR (pick n)), N4_5J.realPt_mem_closure _⟩ : N42_1ChartRead.K))
      atTop (𝓝 ⟨realPt x₀, N4_5J.realPt_mem_closure _⟩) :=
    inv_tendsto_of_uniform tendsto_const_nhds (fun z hz => huniq z (hz.trans hg)) (hg.symm ▸ htend_sph)
  have htend_R : Tendsto (fun n => qR (pick n)) atTop (𝓝 x₀) := by
    have hind : Topology.IsInducing (fun x : ℝ => (⟨realPt x, N4_5J.realPt_mem_closure _⟩ : N42_1ChartRead.K)) :=
      Topology.IsInducing.subtypeMk ((OnePoint.isOpenEmbedding_coe.isInducing).comp Complex.isometry_ofReal.isInducing) _
    rwa [← hind.tendsto_nhds_iff]
  exact htend_R.limUnder_eq

/-- Positive real-affine code `affCode lam y₀ : C(K, Sph)` (`z ↦ lam * z + y₀`, `pole ↦ pole`). -/
def affCode (lam y₀ : ℝ) : C(N42_1ChartRead.K, Sph) :=
  let a := if 0 < lam then lam else 1
  have ha : 0 < a := by dsimp only [a]; split_ifs with h; exact h; exact one_pos
  ⟨fun z => translate (y₀ : ℂ) (dilation a z.1),
    (N5_2.continuous_translate (y₀ : ℂ)).comp ((N61_1.continuous_dilation ha.ne').comp continuous_subtype_val)⟩

theorem affCode_maps (lam y₀ : ℝ) (z : N42_1ChartRead.K) : affCode lam y₀ z ∈ closure half := by
  let a := if 0 < lam then lam else 1
  have ha : 0 < a := by dsimp only [a]; split_ifs with h; exact h; exact one_pos
  have hdil_cl : dilation a z.1 ∈ closure half := by
    have hm : MapsTo (dilation a) half half := by
      rintro _ ⟨w, hw, rfl⟩; refine ⟨(a : ℂ) * w, ?_, rfl⟩
      show 0 < ((a : ℂ) * w).im; simp [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]; exact mul_pos ha hw
    exact hm.closure_of_continuousOn (N61_1.continuous_dilation ha.ne').continuousOn z.2
  exact N5_2L.translate_closure (by simp : ((y₀ : ℂ)).im = 0) hdil_cl

theorem measurable_affCode : Measurable fun p : ℝ × ℝ => affCode p.1 p.2 := by
  apply ContinuousMap.measurable_iff_eval.2
  intro z
  obtain ⟨z, hz⟩ := z
  induction z using OnePoint.rec with
  | infty => exact measurable_const
  | coe w =>
    have h1 : (fun p : ℝ × ℝ => affCode p.1 p.2 ⟨pt w, hz⟩) = fun p =>
        pt (((if 0 < p.1 then p.1 else 1 : ℝ) : ℂ) * w + (p.2 : ℂ)) := by
      funext p; simp [affCode, dilation, translate]
    rw [h1]
    exact OnePoint.continuous_coe.measurable.comp
      (((Complex.continuous_ofReal.measurable.comp
        (Measurable.ite (measurableSet_lt measurable_const measurable_fst) measurable_fst measurable_const)).mul
        measurable_const).add (Complex.continuous_ofReal.measurable.comp measurable_snd))

/-- Canonical 3-point-normalized terminal strip chart `canonNormAt s g y₀ : C(K, Sph)`:
reparametrizes `g` by the positive real affine map sending `pt 0 ↦ g (realPt y₀)`, `pole ↦ pole`,
`realPt s.opp.sign ↦ realPt s.opp.sign` (taking `y₀` explicitly from the word/pocket so pinched
slit charts never need a unique preimage at `pt 0`)! -/
def canonNormAt (s : Side) (g : C(N42_1ChartRead.K, Sph)) (y₀ : ℝ) : C(N42_1ChartRead.K, Sph) :=
  let x₁ := realInvOf (realPt s.opp.sign) g
  N42_1RecordOperations.compCode (g, affCode (s.opp.sign * (x₁ - y₀)) y₀)

theorem measurable_canonNormAt (s : Side) :
    Measurable fun p : C(N42_1ChartRead.K, Sph) × ℝ => canonNormAt s p.1 p.2 :=
  N42_1RecordOperations.measurable_compCode.comp
    (measurable_fst.prodMk (measurable_affCode.comp
      ((measurable_const.mul (((measurable_realInvOf (realPt s.opp.sign)).comp measurable_fst).sub measurable_snd)).prodMk
        measurable_snd)))

/-- **Uniform convergence of `canonNormAt`**: if `g_n → g₀` in `C(K, Sph)`, `yn → y₀`, and
`realPt s.opp.sign` has unique preimage `realPt x₁` under `g₀` (and `xn n` under `g n`) with
`s.opp.sign * (x₁ - y₀) > 0`, then `canonNormAt s (g n) (yn n) → canonNormAt s g₀ y₀`! -/
theorem tendsto_canonNormAt {s : Side} {g : ℕ → C(N42_1ChartRead.K, Sph)} {g₀ : C(N42_1ChartRead.K, Sph)}
    (hg : Tendsto g atTop (𝓝 g₀))
    {y₀ x₁ : ℝ} {yn xn : ℕ → ℝ}
    (hy_tend : Tendsto yn atTop (𝓝 y₀))
    (h1₀ : g₀ ⟨realPt x₁, N4_5J.realPt_mem_closure _⟩ = realPt s.opp.sign)
    (hu1₀ : ∀ z : N42_1ChartRead.K, g₀ z = realPt s.opp.sign → z = ⟨realPt x₁, N4_5J.realPt_mem_closure _⟩)
    (h1n : ∀ n, g n ⟨realPt (xn n), N4_5J.realPt_mem_closure _⟩ = realPt s.opp.sign)
    (hu1n : ∀ n (z : N42_1ChartRead.K), g n z = realPt s.opp.sign → z = ⟨realPt (xn n), N4_5J.realPt_mem_closure _⟩)
    (hlam₀ : 0 < s.opp.sign * (x₁ - y₀)) :
    Tendsto (fun n => canonNormAt s (g n) (yn n)) atTop (𝓝 (canonNormAt s g₀ y₀)) := by
  have hx_tend : Tendsto xn atTop (𝓝 x₁) := by
    have htK := inv_tendsto_of_uniform hg (fun z hz => hu1₀ z (hz.trans h1₀)) (by simp only [h1n, h1₀]; exact tendsto_const_nhds)
    have hind : Topology.IsInducing (fun x : ℝ => (⟨realPt x, N4_5J.realPt_mem_closure _⟩ : N42_1ChartRead.K)) :=
      Topology.IsInducing.subtypeMk ((OnePoint.isOpenEmbedding_coe.isInducing).comp Complex.isometry_ofReal.isInducing) _
    rwa [← hind.tendsto_nhds_iff]
  have hlam_tend : Tendsto (fun n => s.opp.sign * (xn n - yn n)) atTop (𝓝 (s.opp.sign * (x₁ - y₀))) :=
    (hx_tend.sub hy_tend).const_mul s.opp.sign
  have haff_tend : Tendsto (fun n => affCode (s.opp.sign * (xn n - yn n)) (yn n)) atTop
      (𝓝 (affCode (s.opp.sign * (x₁ - y₀)) y₀)) := by
    set lam₀ := s.opp.sign * (x₁ - y₀)
    let lamn : ℕ → ℝ := fun n => s.opp.sign * (xn n - yn n)
    rw [Metric.tendsto_atTop]; intro ε hε
    have hball_inf : Metric.ball (pole : Sph) (ε / 2) ∈ 𝓝 (pole : Sph) := Metric.ball_mem_nhds _ (half_pos hε)
    rw [OnePoint.nhds_infty_eq] at hball_inf
    obtain ⟨C_k, hC_comp, hC_sub⟩ := Filter.mem_cocompact.1 (Filter.mem_map.1 hball_inf)
    obtain ⟨R, hR⟩ := hC_comp.isBounded.subset_closedBall (0 : ℂ)
    set R₀ : ℝ := max R 1
    have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have hout_ball : ∀ w : ℂ, R₀ < ‖w‖ → dist (pt w) pole < ε / 2 := fun w hw => by
      have hw_notC : w ∉ C_k := fun h => by
        have hle := Metric.mem_closedBall.1 (hR h); rw [dist_zero_right] at hle
        linarith [le_max_left R 1]
      exact Metric.mem_ball.1 (hC_sub hw_notC)
    set R₁ : ℝ := (R₀ + |y₀| + 2) / (lam₀ / 2)
    have hR₁_pos : 0 < R₁ := div_pos (by positivity) (half_pos hlam₀)
    set R_big : ℝ := 2 * (lam₀ + 1) * R₁ + |y₀| + 2
    have huc_coe : UniformContinuousOn (fun w : ℂ => (pt w : Sph)) (Metric.closedBall 0 R_big) :=
      (isCompact_closedBall (0 : ℂ) R_big).uniformContinuousOn_of_continuous OnePoint.continuous_coe.continuousOn
    obtain ⟨δ, hδpos, hδ_coe⟩ := Metric.uniformContinuousOn_iff.1 huc_coe ε hε
    have hev_lam : ∀ᶠ n in atTop, |lamn n - lam₀| < min (lam₀ / 2) (δ / (2 * (R₁ + 1))) :=
      (Metric.tendsto_atTop.1 hlam_tend (min (lam₀ / 2) (δ / (2 * (R₁ + 1)))) (lt_min (half_pos hlam₀) (by positivity))) |>
        fun ⟨N, hN⟩ => eventually_atTop.2 ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩
    have hev_y : ∀ᶠ n in atTop, |yn n - y₀| < min 1 (δ / 2) :=
      (Metric.tendsto_atTop.1 hy_tend (min 1 (δ / 2)) (lt_min one_pos (half_pos hδpos))) |>
        fun ⟨N, hN⟩ => eventually_atTop.2 ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hev_lam.and hev_y)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hlam_lt, hy_lt⟩ := hN n hn
    have hlam_pos : 0 < lamn n := by linarith [(abs_lt.1 (hlam_lt.trans_le (min_le_left _ _))).1]
    have hlam_ge : lam₀ / 2 < lamn n := by linarith [(abs_lt.1 (hlam_lt.trans_le (min_le_left _ _))).1]
    have hlam_le : lamn n < 2 * lam₀ := by linarith [(abs_lt.1 (hlam_lt.trans_le (min_le_left _ _))).2]
    have hy_1 : |yn n - y₀| < 1 := hy_lt.trans_le (min_le_left _ _)
    rw [ContinuousMap.dist_lt_iff hε]
    intro z
    obtain ⟨z, hz⟩ := z
    induction z using OnePoint.rec with
    | infty => simp [affCode, dilation, translate, hε]
    | coe w =>
      simp only [affCode, hlam_pos, hlam₀, ↓reduceIte, ContinuousMap.coe_mk, dilation, translate, OnePoint.map_coe]
      by_cases hw : ‖w‖ ≤ R₁
      · have hmem1 : ((lamn n : ℂ) * w + (yn n : ℂ)) ∈ Metric.closedBall (0 : ℂ) R_big := by
          rw [Metric.mem_closedBall, dist_zero_right]
          calc ‖(lamn n : ℂ) * w + (yn n : ℂ)‖ ≤ ‖(lamn n : ℂ) * w‖ + ‖(yn n : ℂ)‖ := norm_add_le _ _
            _ = |lamn n| * ‖w‖ + |yn n| := by simp
            _ ≤ (2 * (lam₀ + 1)) * R₁ + (|y₀| + 1) := by
                rw [abs_of_pos hlam_pos]
                have hyn_le : |yn n| ≤ |y₀| + 1 := by linarith [abs_sub_abs_le_abs_sub (yn n) y₀]
                nlinarith [norm_nonneg w]
            _ ≤ R_big := by dsimp only [R_big]; linarith
        have hmem2 : ((lam₀ : ℂ) * w + (y₀ : ℂ)) ∈ Metric.closedBall (0 : ℂ) R_big := by
          rw [Metric.mem_closedBall, dist_zero_right]
          calc ‖(lam₀ : ℂ) * w + (y₀ : ℂ)‖ ≤ ‖(lam₀ : ℂ) * w‖ + ‖(y₀ : ℂ)‖ := norm_add_le _ _
            _ = |lam₀| * ‖w‖ + |y₀| := by simp
            _ ≤ (2 * (lam₀ + 1)) * R₁ + |y₀| := by rw [abs_of_pos hlam₀]; nlinarith [norm_nonneg w]
            _ ≤ R_big := by dsimp only [R_big]; linarith
        have hdist_w : dist ((lamn n : ℂ) * w + (yn n : ℂ)) ((lam₀ : ℂ) * w + (y₀ : ℂ)) < δ := by
          rw [Complex.dist_eq]
          have hsub : ((lamn n : ℂ) * w + (yn n : ℂ)) - ((lam₀ : ℂ) * w + (y₀ : ℂ)) =
              ((lamn n - lam₀ : ℝ) : ℂ) * w + ((yn n - y₀ : ℝ) : ℂ) := by push_cast; ring
          rw [hsub]
          calc ‖((lamn n - lam₀ : ℝ) : ℂ) * w + ((yn n - y₀ : ℝ) : ℂ)‖
              ≤ ‖((lamn n - lam₀ : ℝ) : ℂ) * w‖ + ‖((yn n - y₀ : ℝ) : ℂ)‖ := norm_add_le _ _
            _ = |lamn n - lam₀| * ‖w‖ + |yn n - y₀| := by simp
            _ < (δ / (2 * (R₁ + 1))) * (R₁ + 1) + δ / 2 := by
                have h1 : |lamn n - lam₀| < δ / (2 * (R₁ + 1)) := hlam_lt.trans_le (min_le_right _ _)
                have h2 : |yn n - y₀| < δ / 2 := hy_lt.trans_le (min_le_right _ _)
                have h3 : |lamn n - lam₀| * ‖w‖ ≤ |lamn n - lam₀| * (R₁ + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
                have h4 : |lamn n - lam₀| * (R₁ + 1) < (δ / (2 * (R₁ + 1))) * (R₁ + 1) :=
                  mul_lt_mul_of_pos_right h1 (by positivity)
                linarith
            _ = δ := by field_simp [show R₁ + 1 ≠ 0 by positivity]; ring
        exact hδ_coe _ hmem1 _ hmem2 hdist_w
      · push_neg at hw
        have h1 : R₀ < ‖(lamn n : ℂ) * w + (yn n : ℂ)‖ := by
          have hyn_le : |yn n| ≤ |y₀| + 1 := by linarith [abs_sub_abs_le_abs_sub (yn n) y₀]
          have htri : ‖(lamn n : ℂ) * w‖ - ‖(yn n : ℂ)‖ ≤ ‖(lamn n : ℂ) * w + (yn n : ℂ)‖ := by
            have := norm_sub_norm_le ((lamn n : ℂ) * w) (-(yn n : ℂ)); simpa using this
          have hprod : R₀ + |y₀| + 2 < (lam₀ / 2) * ‖w‖ := by
            have := mul_lt_mul_of_pos_left hw (half_pos hlam₀)
            rwa [mul_div_cancel₀ _ (half_pos hlam₀).ne'] at this
          have hnorm1 : ‖(lamn n : ℂ) * w‖ = lamn n * ‖w‖ := by simp [abs_of_pos hlam_pos]
          have hnorm2 : ‖(yn n : ℂ)‖ = |yn n| := by simp
          rw [hnorm1, hnorm2] at htri; nlinarith [norm_nonneg w]
        have h2 : R₀ < ‖(lam₀ : ℂ) * w + (y₀ : ℂ)‖ := by
          have htri : ‖(lam₀ : ℂ) * w‖ - ‖(y₀ : ℂ)‖ ≤ ‖(lam₀ : ℂ) * w + (y₀ : ℂ)‖ := by
            have := norm_sub_norm_le ((lam₀ : ℂ) * w) (-(y₀ : ℂ)); simpa using this
          have hprod : R₀ + |y₀| + 2 < (lam₀ / 2) * ‖w‖ := by
            have := mul_lt_mul_of_pos_left hw (half_pos hlam₀)
            rwa [mul_div_cancel₀ _ (half_pos hlam₀).ne'] at this
          have hnorm1 : ‖(lam₀ : ℂ) * w‖ = lam₀ * ‖w‖ := by simp [abs_of_pos hlam₀]
          have hnorm2 : ‖(y₀ : ℂ)‖ = |y₀| := by simp
          rw [hnorm1, hnorm2] at htri; nlinarith [norm_nonneg w]
        calc dist (pt ((lamn n : ℂ) * w + (yn n : ℂ))) (pt ((lam₀ : ℂ) * w + (y₀ : ℂ)))
            ≤ dist (pt ((lamn n : ℂ) * w + (yn n : ℂ))) pole + dist pole (pt ((lam₀ : ℂ) * w + (y₀ : ℂ))) := dist_triangle _ _ _
          _ = dist (pt ((lamn n : ℂ) * w + (yn n : ℂ))) pole + dist (pt ((lam₀ : ℂ) * w + (y₀ : ℂ))) pole := by rw [dist_comm pole]
          _ < ε / 2 + ε / 2 := add_lt_add (hout_ball _ h1) (hout_ball _ h2)
          _ = ε := add_halves ε
  have hcomp_tend : Tendsto (fun n => N42_1RecordOperations.compCode (g n, affCode (s.opp.sign * (xn n - yn n)) (yn n)))
      atTop (𝓝 (N42_1RecordOperations.compCode (g₀, affCode (s.opp.sign * (x₁ - y₀)) y₀))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hug₀ : UniformContinuous g₀ := CompactSpace.uniformContinuous_of_continuous g₀.continuous
    obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.1 hug₀ (ε / 2) (half_pos hε)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hg (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 haff_tend δ hδ
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    rw [ContinuousMap.dist_lt_iff hε]; intro z
    rw [N42_1RecordOperations.compCode_eq (affCode_maps _ _), N42_1RecordOperations.compCode_eq (affCode_maps _ _)]
    have h1 : dist (g n ⟨affCode (s.opp.sign * (xn n - yn n)) (yn n) z, _⟩)
        (g₀ ⟨affCode (s.opp.sign * (xn n - yn n)) (yn n) z, _⟩) < ε / 2 :=
      (ContinuousMap.dist_apply_le_dist _).trans_lt (hN₁ n ((le_max_left N₁ N₂).trans hn))
    have h2 : dist (g₀ ⟨affCode (s.opp.sign * (xn n - yn n)) (yn n) z, _⟩)
        (g₀ ⟨affCode (s.opp.sign * (x₁ - y₀)) y₀ z, _⟩) < ε / 2 :=
      hδg ((ContinuousMap.dist_apply_le_dist _).trans_lt (hN₂ n ((le_max_right N₁ N₂).trans hn)))
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  refine hcomp_tend.congr' (Eventually.of_forall fun n => ?_) |> fun h => by
    rwa [show N42_1RecordOperations.compCode (g₀, affCode (s.opp.sign * (x₁ - y₀)) y₀) = canonNormAt s g₀ y₀ by
      unfold canonNormAt; rw [realInvOf_eq hu1₀ h1₀]] at h
  unfold canonNormAt; rw [realInvOf_eq (hu1n n) (h1n n)]

/-- Canonical 3-point-normalized terminal strip chart `canonNorm s g : C(K, Sph)`:
reparametrizes `g` by the positive real affine map sending `pt 0 ↦ pt 0`, `pole ↦ pole`,
`realPt s.opp.sign ↦ realPt s.opp.sign`! -/
def canonNorm (s : Side) (g : C(N42_1ChartRead.K, Sph)) : C(N42_1ChartRead.K, Sph) :=
  canonNormAt s g (realInvOf (pt 0) g)

theorem measurable_canonNorm (s : Side) : Measurable (canonNorm s) :=
  (measurable_canonNormAt s).comp (measurable_id.prodMk (measurable_realInvOf (pt 0)))

/-- **Uniform convergence of `canonNorm`**: if `g_n → g` in `C(K, Sph)`, `pt 0` and `realPt s.opp.sign`
have unique preimages `realPt y₀, realPt x₁` under `g₀` (and `yn n, xn n` under `g n`) with
`s.opp.sign * (x₁ - y₀) > 0`, then `canonNorm s (g_n) → canonNorm s g` in `C(K, Sph)`! -/
theorem tendsto_canonNorm {s : Side} {g : ℕ → C(N42_1ChartRead.K, Sph)} {g₀ : C(N42_1ChartRead.K, Sph)}
    (hg : Tendsto g atTop (𝓝 g₀))
    {y₀ x₁ : ℝ} {yn xn : ℕ → ℝ}
    (h0₀ : g₀ ⟨realPt y₀, N4_5J.realPt_mem_closure _⟩ = pt 0)
    (h1₀ : g₀ ⟨realPt x₁, N4_5J.realPt_mem_closure _⟩ = realPt s.opp.sign)
    (hu0₀ : ∀ z : N42_1ChartRead.K, g₀ z = pt 0 → z = ⟨realPt y₀, N4_5J.realPt_mem_closure _⟩)
    (hu1₀ : ∀ z : N42_1ChartRead.K, g₀ z = realPt s.opp.sign → z = ⟨realPt x₁, N4_5J.realPt_mem_closure _⟩)
    (h0n : ∀ n, g n ⟨realPt (yn n), N4_5J.realPt_mem_closure _⟩ = pt 0)
    (h1n : ∀ n, g n ⟨realPt (xn n), N4_5J.realPt_mem_closure _⟩ = realPt s.opp.sign)
    (hu0n : ∀ n (z : N42_1ChartRead.K), g n z = pt 0 → z = ⟨realPt (yn n), N4_5J.realPt_mem_closure _⟩)
    (hu1n : ∀ n (z : N42_1ChartRead.K), g n z = realPt s.opp.sign → z = ⟨realPt (xn n), N4_5J.realPt_mem_closure _⟩)
    (hlam₀ : 0 < s.opp.sign * (x₁ - y₀)) :
    Tendsto (fun n => canonNorm s (g n)) atTop (𝓝 (canonNorm s g₀)) := by
  have hy_tend : Tendsto yn atTop (𝓝 y₀) := by
    have htK := inv_tendsto_of_uniform hg (fun z hz => hu0₀ z (hz.trans h0₀)) (by simp only [h0n, h0₀]; exact tendsto_const_nhds)
    have hind : Topology.IsInducing (fun x : ℝ => (⟨realPt x, N4_5J.realPt_mem_closure _⟩ : N42_1ChartRead.K)) :=
      Topology.IsInducing.subtypeMk ((OnePoint.isOpenEmbedding_coe.isInducing).comp Complex.isometry_ofReal.isInducing) _
    rwa [← hind.tendsto_nhds_iff]
  simpa only [canonNorm, realInvOf_eq hu0₀ h0₀, fun n => realInvOf_eq (hu0n n) (h0n n)] using
    tendsto_canonNormAt hg hy_tend h1₀ hu1₀ h1n hu1n hlam₀

/-! ### 6. Joint continuity of chart/curve operations & explicit `canonRem` -/

/-- General uniform convergence of `affCode lam_n y_n → affCode lam₀ y₀` for `lam₀ > 0`. -/
theorem tendsto_affCode {lamn yn : ℕ → ℝ} {lam₀ y₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hlam : Tendsto lamn atTop (𝓝 lam₀)) (hy : Tendsto yn atTop (𝓝 y₀)) :
    Tendsto (fun n => affCode (lamn n) (yn n)) atTop (𝓝 (affCode lam₀ y₀)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hball_inf : Metric.ball (pole : Sph) (ε / 2) ∈ 𝓝 (pole : Sph) := Metric.ball_mem_nhds _ (half_pos hε)
  rw [OnePoint.nhds_infty_eq] at hball_inf
  obtain ⟨C_k, hC_comp, hC_sub⟩ := Filter.mem_cocompact.1 (Filter.mem_map.1 hball_inf)
  obtain ⟨R, hR⟩ := hC_comp.isBounded.subset_closedBall (0 : ℂ)
  set R₀ : ℝ := max R 1
  have hout_ball : ∀ w : ℂ, R₀ < ‖w‖ → dist (pt w) pole < ε / 2 := fun w hw => by
    have hw_notC : w ∉ C_k := fun h => by
      have hle := Metric.mem_closedBall.1 (hR h); rw [dist_zero_right] at hle; linarith [le_max_left R 1]
    exact Metric.mem_ball.1 (hC_sub hw_notC)
  set R₁ : ℝ := (R₀ + |y₀| + 2) / (lam₀ / 2)
  have hR₁_pos : 0 < R₁ := div_pos (by have : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1); positivity) (half_pos hlam₀)
  set R_big : ℝ := 2 * (lam₀ + 1) * R₁ + |y₀| + 2
  have huc_coe : UniformContinuousOn (fun w : ℂ => (pt w : Sph)) (Metric.closedBall 0 R_big) :=
    (isCompact_closedBall (0 : ℂ) R_big).uniformContinuousOn_of_continuous OnePoint.continuous_coe.continuousOn
  obtain ⟨δ, hδpos, hδ_coe⟩ := Metric.uniformContinuousOn_iff.1 huc_coe ε hε
  have hev_lam : ∀ᶠ n in atTop, |lamn n - lam₀| < min (lam₀ / 2) (δ / (2 * (R₁ + 1))) :=
    (Metric.tendsto_atTop.1 hlam (min (lam₀ / 2) (δ / (2 * (R₁ + 1)))) (lt_min (half_pos hlam₀) (by positivity))) |>
      fun ⟨N, hN⟩ => eventually_atTop.2 ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩
  have hev_y : ∀ᶠ n in atTop, |yn n - y₀| < min 1 (δ / 2) :=
    (Metric.tendsto_atTop.1 hy (min 1 (δ / 2)) (lt_min one_pos (half_pos hδpos))) |>
      fun ⟨N, hN⟩ => eventually_atTop.2 ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev_lam.and hev_y)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hlam_lt, hy_lt⟩ := hN n hn
  have hlam_pos : 0 < lamn n := by linarith [(abs_lt.1 (hlam_lt.trans_le (min_le_left _ _))).1]
  have hlam_ge : lam₀ / 2 < lamn n := by linarith [(abs_lt.1 (hlam_lt.trans_le (min_le_left _ _))).1]
  have hlam_le : lamn n < 2 * lam₀ := by linarith [(abs_lt.1 (hlam_lt.trans_le (min_le_left _ _))).2]
  have hy_1 : |yn n - y₀| < 1 := hy_lt.trans_le (min_le_left _ _)
  rw [ContinuousMap.dist_lt_iff hε]; intro z; obtain ⟨z, hz⟩ := z
  induction z using OnePoint.rec with
  | infty => simp [affCode, dilation, translate, hε]
  | coe w =>
    simp only [affCode, hlam_pos, hlam₀, ↓reduceIte, ContinuousMap.coe_mk, dilation, translate, OnePoint.map_coe]
    by_cases hw : ‖w‖ ≤ R₁
    · have hmem1 : ((lamn n : ℂ) * w + (yn n : ℂ)) ∈ Metric.closedBall (0 : ℂ) R_big := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖(lamn n : ℂ) * w + (yn n : ℂ)‖ ≤ ‖(lamn n : ℂ) * w‖ + ‖(yn n : ℂ)‖ := norm_add_le _ _
          _ = |lamn n| * ‖w‖ + |yn n| := by simp
          _ ≤ (2 * (lam₀ + 1)) * R₁ + (|y₀| + 1) := by
              rw [abs_of_pos hlam_pos]
              have hyn_le : |yn n| ≤ |y₀| + 1 := by linarith [abs_sub_abs_le_abs_sub (yn n) y₀]
              nlinarith [norm_nonneg w]
          _ ≤ R_big := by dsimp only [R_big]; linarith
      have hmem2 : ((lam₀ : ℂ) * w + (y₀ : ℂ)) ∈ Metric.closedBall (0 : ℂ) R_big := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖(lam₀ : ℂ) * w + (y₀ : ℂ)‖ ≤ ‖(lam₀ : ℂ) * w‖ + ‖(y₀ : ℂ)‖ := norm_add_le _ _
          _ = |lam₀| * ‖w‖ + |y₀| := by simp
          _ ≤ (2 * (lam₀ + 1)) * R₁ + |y₀| := by rw [abs_of_pos hlam₀]; nlinarith [norm_nonneg w]
          _ ≤ R_big := by dsimp only [R_big]; linarith
      have hdist_w : dist ((lamn n : ℂ) * w + (yn n : ℂ)) ((lam₀ : ℂ) * w + (y₀ : ℂ)) < δ := by
        rw [Complex.dist_eq]
        have hsub : ((lamn n : ℂ) * w + (yn n : ℂ)) - ((lam₀ : ℂ) * w + (y₀ : ℂ)) =
            ((lamn n - lam₀ : ℝ) : ℂ) * w + ((yn n - y₀ : ℝ) : ℂ) := by push_cast; ring
        rw [hsub]
        calc ‖((lamn n - lam₀ : ℝ) : ℂ) * w + ((yn n - y₀ : ℝ) : ℂ)‖
            ≤ ‖((lamn n - lam₀ : ℝ) : ℂ) * w‖ + ‖((yn n - y₀ : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = |lamn n - lam₀| * ‖w‖ + |yn n - y₀| := by simp
          _ < (δ / (2 * (R₁ + 1))) * (R₁ + 1) + δ / 2 := by
              have h1 : |lamn n - lam₀| < δ / (2 * (R₁ + 1)) := hlam_lt.trans_le (min_le_right _ _)
              have h2 : |yn n - y₀| < δ / 2 := hy_lt.trans_le (min_le_right _ _)
              have h3 : |lamn n - lam₀| * ‖w‖ ≤ |lamn n - lam₀| * (R₁ + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
              have h4 : |lamn n - lam₀| * (R₁ + 1) < (δ / (2 * (R₁ + 1))) * (R₁ + 1) :=
                mul_lt_mul_of_pos_right h1 (by positivity)
              linarith
          _ = δ := by field_simp [show R₁ + 1 ≠ 0 by positivity]; ring
      exact hδ_coe _ hmem1 _ hmem2 hdist_w
    · push_neg at hw
      have h1 : R₀ < ‖(lamn n : ℂ) * w + (yn n : ℂ)‖ := by
        have hyn_le : |yn n| ≤ |y₀| + 1 := by linarith [abs_sub_abs_le_abs_sub (yn n) y₀]
        have htri : ‖(lamn n : ℂ) * w‖ - ‖(yn n : ℂ)‖ ≤ ‖(lamn n : ℂ) * w + (yn n : ℂ)‖ := by
          simpa using norm_sub_norm_le ((lamn n : ℂ) * w) (-(yn n : ℂ))
        have hprod : R₀ + |y₀| + 2 < (lam₀ / 2) * ‖w‖ := by
          have := mul_lt_mul_of_pos_left hw (half_pos hlam₀); rwa [mul_div_cancel₀ _ (half_pos hlam₀).ne'] at this
        have hnorm1 : ‖(lamn n : ℂ) * w‖ = lamn n * ‖w‖ := by simp [abs_of_pos hlam_pos]
        have hnorm2 : ‖(yn n : ℂ)‖ = |yn n| := by simp
        rw [hnorm1, hnorm2] at htri; nlinarith [norm_nonneg w]
      have h2 : R₀ < ‖(lam₀ : ℂ) * w + (y₀ : ℂ)‖ := by
        have htri : ‖(lam₀ : ℂ) * w‖ - ‖(y₀ : ℂ)‖ ≤ ‖(lam₀ : ℂ) * w + (y₀ : ℂ)‖ := by
          simpa using norm_sub_norm_le ((lam₀ : ℂ) * w) (-(y₀ : ℂ))
        have hprod : R₀ + |y₀| + 2 < (lam₀ / 2) * ‖w‖ := by
          have := mul_lt_mul_of_pos_left hw (half_pos hlam₀); rwa [mul_div_cancel₀ _ (half_pos hlam₀).ne'] at this
        have hnorm1 : ‖(lam₀ : ℂ) * w‖ = lam₀ * ‖w‖ := by simp [abs_of_pos hlam₀]
        have hnorm2 : ‖(y₀ : ℂ)‖ = |y₀| := by simp
        rw [hnorm1, hnorm2] at htri; nlinarith [norm_nonneg w]
      calc dist (pt ((lamn n : ℂ) * w + (yn n : ℂ))) (pt ((lam₀ : ℂ) * w + (y₀ : ℂ)))
          ≤ dist (pt ((lamn n : ℂ) * w + (yn n : ℂ))) pole + dist (pt ((lam₀ : ℂ) * w + (y₀ : ℂ))) pole := by
            rw [dist_comm (pt ((lam₀ : ℂ) * w + (y₀ : ℂ)))]; exact dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (hout_ball _ h1) (hout_ball _ h2)
        _ = ε := add_halves ε

/-- Joint uniform convergence of `compCode (F_n, G_n) → compCode (F₀, G₀)` on `C(K, Sph)`. -/
theorem tendsto_compCode {F G : ℕ → C(N42_1ChartRead.K, Sph)} {F₀ G₀ : C(N42_1ChartRead.K, Sph)}
    (hF : Tendsto F atTop (𝓝 F₀)) (hG : Tendsto G atTop (𝓝 G₀))
    (hGm : ∀ n z, G n z ∈ closure half) (hG₀m : ∀ z, G₀ z ∈ closure half) :
    Tendsto (fun n => N42_1RecordOperations.compCode (F n, G n)) atTop
      (𝓝 (N42_1RecordOperations.compCode (F₀, G₀))) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have huF : UniformContinuous F₀ := CompactSpace.uniformContinuous_of_continuous F₀.continuous
  obtain ⟨δ, hδ, hδF⟩ := Metric.uniformContinuous_iff.1 huF (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hF (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hG δ hδ
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]; intro z
  rw [N42_1RecordOperations.compCode_eq (hGm n), N42_1RecordOperations.compCode_eq hG₀m]
  have h1 : dist (F n ⟨G n z, hGm n z⟩) (F₀ ⟨G n z, hGm n z⟩) < ε / 2 :=
    (ContinuousMap.dist_apply_le_dist _).trans_lt (hN₁ n ((le_max_left N₁ N₂).trans hn))
  have h2 : dist (F₀ ⟨G n z, hGm n z⟩) (F₀ ⟨G₀ z, hG₀m z⟩) < ε / 2 :=
    hδF ((ContinuousMap.dist_apply_le_dist _).trans_lt (hN₂ n ((le_max_right N₁ N₂).trans hn)))
  exact (dist_triangle _ _ _).trans_lt (by linarith)

theorem tendsto_translateCode {xn : ℕ → ℝ} {x₀ : ℝ} (hx : Tendsto xn atTop (𝓝 x₀)) :
    Tendsto (fun n => N42_1RecordOperations.translateCode (xn n)) atTop
      (𝓝 (N42_1RecordOperations.translateCode x₀)) := by
  have heq : ∀ x : ℝ, N42_1RecordOperations.translateCode x = affCode 1 x := fun x => by
    ext z; obtain ⟨z, hz⟩ := z; induction z using OnePoint.rec <;>
      simp [N42_1RecordOperations.translateCode, affCode, dilation, translate]
  simp only [heq]
  exact tendsto_affCode one_pos tendsto_const_nhds hx

theorem tendsto_rawLine {xn : ℕ → ℝ} {x₀ : ℝ} (hx : Tendsto xn atTop (𝓝 x₀)) :
    Tendsto (fun n => Curve.ofRaw (N42_1RecordOperations.rawLine (xn n))) atTop
      (𝓝 (Curve.ofRaw (N42_1RecordOperations.rawLine x₀))) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have huc : UniformContinuousOn (fun x : ℝ => realPt x) (Metric.closedBall 0 (|x₀| + 2)) :=
    (isCompact_closedBall (0 : ℝ) (|x₀| + 2)).uniformContinuousOn_of_continuous
      (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / (2 * π)) (div_pos hε (by positivity))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hx (min 1 δ) (lt_min one_pos hδpos)
  refine ⟨N, fun n hn => ?_⟩
  rw [CurveBorel.dist_eq_fd, CurveBorel.fd_ofRaw]
  have hlt1 : |xn n - x₀| < 1 := (Real.dist_eq _ _ ▸ hN n hn).trans_le (min_le_left _ _)
  have hltδ : |xn n - x₀| < δ := (Real.dist_eq _ _ ▸ hN n hn).trans_le (min_le_right _ _)
  refine lt_of_le_of_lt (CurveBorel.matchCost_le_mc _ _ (Homeomorph.refl unitInterval)) ?_
  refine lt_of_le_of_lt (CurveBorel.mc_le _ _ (Homeomorph.refl unitInterval) (r := ε / 2) fun u => ?_) (half_lt_self hε)
  have hm1 : (u : ℝ) * xn n ∈ Metric.closedBall (0 : ℝ) (|x₀| + 2) := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg u.2.1]
    have hx_le : |xn n| ≤ |x₀| + 1 := by linarith [abs_sub_abs_le_abs_sub (xn n) x₀]
    nlinarith [u.2.2, abs_nonneg (xn n)]
  have hm2 : (u : ℝ) * x₀ ∈ Metric.closedBall (0 : ℝ) (|x₀| + 2) := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg u.2.1]
    nlinarith [u.2.2, abs_nonneg x₀]
  have hd : dist ((u : ℝ) * xn n) ((u : ℝ) * x₀) < δ := by
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg u.2.1]
    nlinarith [u.2.2, abs_nonneg (xn n - x₀)]
  have hsp := hδ _ hm1 _ hm2 hd
  calc sdist (realPt ((u : ℝ) * xn n)) (realPt ((u : ℝ) * x₀))
      ≤ π / 2 * dist (realPt ((u : ℝ) * xn n)) (realPt ((u : ℝ) * x₀)) := CurveBorel.sdist_le_dist _ _
    _ ≤ π / 2 * (ε / (2 * π)) := mul_le_mul_of_nonneg_left hsp.le (by positivity)
    _ = ε / 4 := by field_simp [Real.pi_pos.ne']; ring
    _ ≤ ε / 2 := by linarith

/-- Joint `Curve.fd`-continuity of `mapCurve F c` when `F_n → F₀` in `C(K, Sph)` and `c_n → c₀` in `Curve.fd`
(for curves inside `closure half`). -/
theorem tendsto_mapCurve_of_cl {F : ℕ → C(N42_1ChartRead.K, Sph)} {F₀ : C(N42_1ChartRead.K, Sph)}
    {c : ℕ → Curve} {c₀ : Curve}
    (hF : Tendsto F atTop (𝓝 F₀)) (hc : Tendsto c atTop (𝓝 c₀))
    (hcm : ∀ n, (c n).trace ⊆ closure half) (hc₀m : c₀.trace ⊆ closure half) :
    Tendsto (fun n => N42_1RecordOperations.mapCurve (F n) (c n)) atTop
      (𝓝 (N42_1RecordOperations.mapCurve F₀ c₀)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have huF : UniformContinuous F₀ := CompactSpace.uniformContinuous_of_continuous F₀.continuous
  obtain ⟨δ, hδpos, hδF⟩ := Metric.uniformContinuous_iff.1 huF (ε / (4 * π)) (div_pos hε (by positivity))
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hF (ε / (4 * π)) (div_pos hε (by positivity))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hc δ hδpos
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rw [CurveBorel.dist_eq_fd]
  have hmc : matchCost (c n).rep c₀.rep < δ := by
    have h1 := hN₂ n ((le_max_right N₁ N₂).trans hn)
    rw [CurveBorel.dist_eq_fd] at h1
    rwa [← N1_2.ofRaw_rep (c n), ← N1_2.ofRaw_rep c₀, CurveBorel.fd_ofRaw] at h1
  obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt hmc
  have hraw_eq : ∀ (G : C(N42_1ChartRead.K, Sph)) (γ : Curve), γ.trace ⊆ closure half →
      N42_1RecordOperations.mapCurve G γ =
      Curve.ofRaw ⟨fun u => G ⟨γ.rep u, by
        have : γ.rep u ∈ γ.trace := ⟨u, u.2, by rw [N1_2.run_eq_rep]⟩
        exact ‹γ.trace ⊆ closure half› this⟩,
        G.continuous.comp (γ.rep.continuous.subtype_mk _)⟩ := fun G γ hγ => by
    rw [N42_1RecordOperations.mapCurve_eq (f := fun z => if h : z ∈ closure half then G ⟨z, h⟩ else pole)
      (G.continuous.continuousOn.congr fun z hz => by simp [hz]) (fun z => by simp [z.2]) hγ]
    unfold Curve.map; rw [N1_2.ofFun_eq_ofRaw]
    intro u; simp only [Function.comp_apply, N1_2.run_eq_rep]
    have hmem : γ.rep u ∈ closure half := hγ ⟨u, u.2, by rw [N1_2.run_eq_rep]⟩
    simp [hmem]
  rw [hraw_eq (F n) (c n) (hcm n), hraw_eq F₀ c₀ hc₀m, CurveBorel.fd_ofRaw]
  refine lt_of_le_of_lt (CurveBorel.matchCost_le_mc _ _ e) ?_
  refine lt_of_le_of_lt (CurveBorel.mc_le _ _ e (r := ε / 2) fun u => ?_) (half_lt_self hε)
  have hdu : dist ((c n).rep u) (c₀.rep (e u)) < δ :=
    (CurveBorel.dist_le_sdist _ _).trans_lt ((CurveBorel.le_mc _ _ e u).trans_lt he)
  have h1 : dist (F n ⟨(c n).rep u, _⟩) (F₀ ⟨(c n).rep u, _⟩) < ε / (4 * π) :=
    (ContinuousMap.dist_apply_le_dist _).trans_lt (hN₁ n ((le_max_left N₁ N₂).trans hn))
  have h2 : dist (F₀ ⟨(c n).rep u, _⟩) (F₀ ⟨c₀.rep (e u), _⟩) < ε / (4 * π) := hδF hdu
  have htri : dist (F n ⟨(c n).rep u, _⟩) (F₀ ⟨c₀.rep (e u), _⟩) < ε / (2 * π) :=
    (dist_triangle _ _ _).trans_lt (by linarith)
  calc sdist (F n ⟨(c n).rep u, _⟩) (F₀ ⟨c₀.rep (e u), _⟩)
      ≤ π / 2 * dist (F n ⟨(c n).rep u, _⟩) (F₀ ⟨c₀.rep (e u), _⟩) := CurveBorel.sdist_le_dist _ _
    _ ≤ π / 2 * (ε / (2 * π)) := mul_le_mul_of_nonneg_left htri.le (by positivity)
    _ = ε / 4 := by field_simp [Real.pi_pos.ne']; ring
    _ ≤ ε / 2 := by linarith

/-- Joint `Curve.fd`-continuity of `Curve.join` on matching curves! -/
theorem tendsto_join_fd {a b : ℕ → Curve} {a₀ b₀ : Curve}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hm : ∀ n, (a n).finish = (b n).start) (hm₀ : a₀.finish = b₀.start) :
    Tendsto (fun n => (a n).join (b n)) atTop (𝓝 (a₀.join b₀)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 ha (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hb (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rw [CurveBorel.dist_eq_fd]
  have hmca : matchCost (a n).rep a₀.rep < ε / 2 := by
    have h1 := hN₁ n ((le_max_left N₁ N₂).trans hn); rw [CurveBorel.dist_eq_fd] at h1
    rwa [← N1_2.ofRaw_rep (a n), ← N1_2.ofRaw_rep a₀, CurveBorel.fd_ofRaw] at h1
  have hmcb : matchCost (b n).rep b₀.rep < ε / 2 := by
    have h1 := hN₂ n ((le_max_right N₁ N₂).trans hn); rw [CurveBorel.dist_eq_fd] at h1
    rwa [← N1_2.ofRaw_rep (b n), ← N1_2.ofRaw_rep b₀, CurveBorel.fd_ofRaw] at h1
  obtain ⟨e₁, he₁⟩ := CurveBorel.exists_mc_lt hmca
  obtain ⟨e₂, he₂⟩ := CurveBorel.exists_mc_lt hmcb
  -- Stitch `e₁` on `[0, 1/2]` and `e₂` on `[1/2, 1]` into an order-preserving homeomorphism `e` of `unitInterval`!
  let halfPt : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let f : unitInterval → unitInterval := fun u =>
    if h : (u : ℝ) ≤ 1 / 2 then
      ⟨(e₁ ⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩ : ℝ) / 2,
        div_nonneg (e₁ _).2.1 (by norm_num), by linarith [(e₁ _).2.2]⟩
    else
      ⟨1 / 2 + (e₂ ⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ : ℝ) / 2,
        by linarith [(e₂ _).2.1], by linarith [(e₂ _).2.2]⟩
  let g : unitInterval → unitInterval := fun u =>
    if h : (u : ℝ) ≤ 1 / 2 then
      ⟨(e₁.symm ⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩ : ℝ) / 2,
        div_nonneg (e₁.symm _).2.1 (by norm_num), by linarith [(e₁.symm _).2.2]⟩
    else
      ⟨1 / 2 + (e₂.symm ⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ : ℝ) / 2,
        by linarith [(e₂.symm _).2.1], by linarith [(e₂.symm _).2.2]⟩
  have he1_0 : e₁ 0 = 0 := e₁.map_bot
  have he1_1 : e₁ 1 = 1 := e₁.map_top
  have he2_0 : e₂ 0 = 0 := e₂.map_bot
  have he2_1 : e₂ 1 = 1 := e₂.map_top
  have he2s_0 : e₂.symm 0 = 0 := e₂.symm.map_bot
  have hfg : Function.LeftInverse g f := fun u => by
    by_cases hu : (u : ℝ) ≤ 1 / 2
    · have hfu : (f u : ℝ) ≤ 1 / 2 := by simp only [f, hu, ↓reduceDIte]; linarith [(e₁ _).2.2]
      apply Subtype.ext; simp only [g, hfu, ↓reduceDIte, f, hu]
      have : (⟨2 * ((e₁ ⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩ : ℝ) / 2), _, _⟩ : unitInterval) =
          e₁ ⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩ := Subtype.ext (by ring)
      rw [this, e₁.symm_apply_apply]; ring
    · have hpos : 0 < (e₂ ⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ : ℝ) := by
        have hne : (⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ : unitInterval) ≠ 0 := fun h => by
          have := congrArg Subtype.val h; simp at this; linarith
        exact lt_of_le_of_ne (e₂ _).2.1 fun h0 => hne (e₂.injective (Subtype.ext (by rw [← h0, he2_0]; rfl)))
      have hfu : ¬ (f u : ℝ) ≤ 1 / 2 := by simp only [f, hu, ↓reduceDIte]; linarith
      apply Subtype.ext; simp only [g, hfu, ↓reduceDIte, f, hu]
      have : (⟨2 * (1 / 2 + (e₂ ⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ : ℝ) / 2) - 1, _, _⟩ : unitInterval) =
          e₂ ⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ := Subtype.ext (by ring)
      rw [this, e₂.symm_apply_apply]; ring
  have hgf : Function.RightInverse g f := fun u => by
    by_cases hu : (u : ℝ) ≤ 1 / 2
    · have hgu : (g u : ℝ) ≤ 1 / 2 := by simp only [g, hu, ↓reduceDIte]; linarith [(e₁.symm _).2.2]
      apply Subtype.ext; simp only [f, hgu, ↓reduceDIte, g, hu]
      have : (⟨2 * ((e₁.symm ⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩ : ℝ) / 2), _, _⟩ : unitInterval) =
          e₁.symm ⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩ := Subtype.ext (by ring)
      rw [this, e₁.apply_symm_apply]; ring
    · have hpos : 0 < (e₂.symm ⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ : ℝ) := by
        have hne : (⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ : unitInterval) ≠ 0 := fun h => by
          have := congrArg Subtype.val h; simp at this; linarith
        exact lt_of_le_of_ne (e₂.symm _).2.1 fun h0 => hne (e₂.symm.injective (Subtype.ext (by rw [← h0, he2s_0]; rfl)))
      have hgu : ¬ (g u : ℝ) ≤ 1 / 2 := by simp only [g, hu, ↓reduceDIte]; linarith
      apply Subtype.ext; simp only [f, hgu, ↓reduceDIte, g, hu]
      have : (⟨2 * (1 / 2 + (e₂.symm ⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ : ℝ) / 2) - 1, _, _⟩ : unitInterval) =
          e₂.symm ⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ := Subtype.ext (by ring)
      rw [this, e₂.apply_symm_apply]; ring
  have hf_mono : Monotone f := fun u v huv => by
    change (f u : ℝ) ≤ (f v : ℝ)
    by_cases hu : (u : ℝ) ≤ 1 / 2 <;> by_cases hv : (v : ℝ) ≤ 1 / 2
    · simp only [f, hu, hv, ↓reduceDIte]
      have hle : (⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩ : unitInterval) ≤
          ⟨2 * (v : ℝ), by linarith [v.2.1], by linarith⟩ := by show 2 * (u : ℝ) ≤ 2 * (v : ℝ); linarith [show (u : ℝ) ≤ v from huv]
      have := e₁.monotone hle; change (e₁ _ : ℝ) ≤ (e₁ _ : ℝ) at this; linarith
    · simp only [f, hu, hv, ↓reduceDIte]; linarith [(e₁ _).2.2, (e₂ _).2.1]
    · exact absurd ((show (u : ℝ) ≤ v from huv).trans hv) hu
    · simp only [f, hu, hv, ↓reduceDIte]
      have hle : (⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ : unitInterval) ≤
          ⟨2 * (v : ℝ) - 1, by linarith, by linarith [v.2.2]⟩ := by show 2 * (u : ℝ) - 1 ≤ 2 * (v : ℝ) - 1; linarith [show (u : ℝ) ≤ v from huv]
      have := e₂.monotone hle; change (e₂ _ : ℝ) ≤ (e₂ _ : ℝ) at this; linarith
  have hg_mono : Monotone g := fun u v huv => by
    change (g u : ℝ) ≤ (g v : ℝ)
    by_cases hu : (u : ℝ) ≤ 1 / 2 <;> by_cases hv : (v : ℝ) ≤ 1 / 2
    · simp only [g, hu, hv, ↓reduceDIte]
      have hle : (⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩ : unitInterval) ≤
          ⟨2 * (v : ℝ), by linarith [v.2.1], by linarith⟩ := by show 2 * (u : ℝ) ≤ 2 * (v : ℝ); linarith [show (u : ℝ) ≤ v from huv]
      have := e₁.symm.monotone hle; change (e₁.symm _ : ℝ) ≤ (e₁.symm _ : ℝ) at this; linarith
    · simp only [g, hu, hv, ↓reduceDIte]; linarith [(e₁.symm _).2.2, (e₂.symm _).2.1]
    · exact absurd ((show (u : ℝ) ≤ v from huv).trans hv) hu
    · simp only [g, hu, hv, ↓reduceDIte]
      have hle : (⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ : unitInterval) ≤
          ⟨2 * (v : ℝ) - 1, by linarith, by linarith [v.2.2]⟩ := by show 2 * (u : ℝ) - 1 ≤ 2 * (v : ℝ) - 1; linarith [show (u : ℝ) ≤ v from huv]
      have := e₂.symm.monotone hle; change (e₂.symm _ : ℝ) ≤ (e₂.symm _ : ℝ) at this; linarith
  let e : unitInterval ≃o unitInterval :=
    { toFun := f, invFun := g, left_inv := hfg, right_inv := hgf,
      map_rel_iff' := fun {u v} => ⟨fun h => by simpa [hfg u, hfg v] using hg_mono h, fun h => hf_mono h⟩ }
  have hjoin_raw : ∀ (x y : Curve), x.finish = y.start →
      x.join y = Curve.ofRaw ⟨fun u => N1_1J.joinF x y u, (N1_1J.continuous_joinF ‹_›).comp continuous_subtype_val⟩ := fun x y hxy => by
    rw [N1_1J.join_eq, N1_2.ofFun_eq_ofRaw]; intro u; rfl
  rw [hjoin_raw (a n) (b n) (hm n), hjoin_raw a₀ b₀ hm₀, CurveBorel.fd_ofRaw]
  refine lt_of_le_of_lt (CurveBorel.matchCost_le_mc _ _ e) ?_
  refine lt_of_le_of_lt (CurveBorel.mc_le _ _ e (r := ε / 2) fun u => ?_) (half_lt_self hε)
  by_cases hu : (u : ℝ) ≤ 1 / 2
  · have heu : (e u : ℝ) ≤ 1 / 2 := by simp only [e, OrderIso.coe_mk, Equiv.coe_fn_mk, f, hu, ↓reduceDIte]; linarith [(e₁ _).2.2]
    have h1 : N1_1J.joinF (a n) (b n) u = (a n).rep ⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩ := by
      simp [N1_1J.joinF, hu, N1_2.run_eq_rep]
    have h2 : N1_1J.joinF a₀ b₀ (e u) = a₀.rep (e₁ ⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩) := by
      simp only [N1_1J.joinF, heu, ↓reduceIte, N1_2.run_eq_rep]
      congr 1; apply Subtype.ext; simp [e, f, hu]; ring
    rw [h1, h2]
    exact (CurveBorel.le_mc _ _ e₁ _).trans he₁.le
  · have hpos : 0 < (e₂ ⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ : ℝ) := by
      have hne : (⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ : unitInterval) ≠ 0 := fun h => by
        have := congrArg Subtype.val h; simp at this; linarith
      exact lt_of_le_of_ne (e₂ _).2.1 fun h0 => hne (e₂.injective (Subtype.ext (by rw [← h0, he2_0]; rfl)))
    have heu : ¬ (e u : ℝ) ≤ 1 / 2 := by simp only [e, OrderIso.coe_mk, Equiv.coe_fn_mk, f, hu, ↓reduceDIte]; linarith
    have h1 : N1_1J.joinF (a n) (b n) u = (b n).rep ⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ := by
      simp [N1_1J.joinF, hu, N1_2.run_eq_rep]
    have h2 : N1_1J.joinF a₀ b₀ (e u) = b₀.rep (e₂ ⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩) := by
      simp only [N1_1J.joinF, heu, ↓reduceIte, N1_2.run_eq_rep]
      congr 1; apply Subtype.ext; simp [e, f, hu]; ring
    rw [h1, h2]
    exact (CurveBorel.le_mc _ _ e₂ _).trans he₂.le

/-- Explicit Borel-measurable terminal remaining wall from a connect terminal `(w, y₀, lam)`:
reads the strictly positive affine-shifted marks `(s.sign * (m - y₀) / lam, ρ)` from `w.atSide s.opp`
with `m.1 ≠ y₀` (dropping any `y₀`-mark, collapsing `0`-marks into one step with jump
`2 + w.cum s 0 + w.cum s.opp 0`, and filtering out zero jumps!). Works for ALL `k ∈ (0, 4]` and
all valid walls `u`, even when `y₀` is not a mark of `w.atSide s.opp`. -/
def canonRemConnect (s : Side) (w : Word) (y₀ lam : ℝ) : Wall :=
  let opp := w.atSide s.opp
  let lam' := if 0 < lam then lam else 1
  if y₀ = 0 then
    ⟨2 + w.cum s 0, []⟩
  else
    let before := opp.reverse.filter (fun m => decide (m.1 ≠ y₀))
    let inner := before.filter (fun m => decide (m.1 ≠ 0))
    let bot := -(before.foldl (fun acc m => acc + m.2) 0)
    let zeroJump := 2 + w.cum s 0 + w.cum s.opp 0
    let rawSteps : List (ℝ × ℝ) :=
      (inner.map fun m => (s.sign * (m.1 - y₀) / lam', m.2)) ++
      [(s.sign * (0 - y₀) / lam', zeroJump)]
    ⟨bot, rawSteps.filter (fun p => decide (p.2 ≠ 0))⟩

/-- Explicit Borel-measurable terminal remaining wall from an active terminal `(w, q, yF, y₀, lam)`:
same formula as `canonRemConnect`, filtering `opp.reverse` by `m.1 ≠ yF`, pulling back through
`realInvOf (realPt m) q`, and with `0`-jump equal to `w.cum s.opp 0` (since `q.pocketHeights = -s.sign * lam k` on `s.ray`!). -/
def canonRemActive (s : Side) (w : Word) (q : C(N42_1ChartRead.K, Sph)) (yF y₀ lam : ℝ) : Wall :=
  let opp := w.atSide s.opp
  let lam' := if 0 < lam then lam else 1
  if yF = 0 then
    ⟨0, []⟩
  else
    let before := opp.reverse.filter (fun m => decide (m.1 ≠ yF))
    let inner := before.filter (fun m => decide (m.1 ≠ 0))
    let bot := -(before.foldl (fun acc m => acc + m.2) 0)
    let zeroJump := w.cum s.opp 0
    let rawSteps : List (ℝ × ℝ) :=
      (inner.map fun m => (s.sign * (realInvOf (realPt m.1) q - y₀) / lam', m.2)) ++
      [(s.sign * (0 - y₀) / lam', zeroJump)]
    ⟨bot, rawSteps.filter (fun p => decide (p.2 ≠ 0))⟩

theorem canonRemConnect_moving {s : Side} {w : Word} {v : ℕ → Word}
    (hpat : ∀ n, wordPat (v n) = wordPat w)
    (hpos : ∀ s' i, Tendsto (fun n => position (v n) s' i) atTop (𝓝 (position w s' i)))
    {y₀ lam : ℝ} {yn lamn : ℕ → ℝ} (hlam : 0 < lam)
    (hy0 : ∀ n, yn n = 0 ↔ y₀ = 0)
    (heqy : ∀ n, ((v n).atSide s.opp).map (fun m => decide (m.1 = yn n)) =
      (w.atSide s.opp).map (fun m => decide (m.1 = y₀)))
    (hy : Tendsto yn atTop (𝓝 y₀)) (hl : Tendsto lamn atTop (𝓝 lam))
    (hval₀ : (canonRemConnect s w y₀ lam).valid)
    (hvaln : ∀ n, (canonRemConnect s (v n) (yn n) (lamn n)).valid) :
    WallMoving (canonRemConnect s w y₀ lam) (fun n => canonRemConnect s (v n) (yn n) (lamn n)) := by
  -- Both `bottom` and `steps.map Prod.snd` depend ONLY on `wordPat`, while every step position
  -- is a continuous function `s.sign * (m - y₀) / lam`!
  have hwt_opp : ∀ n, ((v n).atSide s.opp).map Prod.snd = (w.atSide s.opp).map Prod.snd := fun n => by
    have h := hpat n; cases s <;> [exact congrArg (fun p => p.2.1) h; exact congrArg (fun p => p.1) h]
  have hzero_opp : ∀ n, ((v n).atSide s.opp).map (fun m => decide (m.1 = 0)) =
      (w.atSide s.opp).map (fun m => decide (m.1 = 0)) := fun n => by
    have h := hpat n; cases s <;> [exact congrArg (fun p => p.2.2.2) h; exact congrArg (fun p => p.2.2.1) h]
  have hwt_s : ∀ n, ((v n).atSide s).map Prod.snd = (w.atSide s).map Prod.snd := fun n => by
    have h := hpat n; cases s <;> [exact congrArg (fun p => p.1) h; exact congrArg (fun p => p.2.1) h]
  have hzero_s : ∀ n, ((v n).atSide s).map (fun m => decide (m.1 = 0)) =
      (w.atSide s).map (fun m => decide (m.1 = 0)) := fun n => by
    have h := hpat n; cases s <;> [exact congrArg (fun p => p.2.2.1) h; exact congrArg (fun p => p.2.2.2) h]
  have hcum0 : ∀ n d, (v n).cum d 0 = w.cum d 0 := fun n d => by
    unfold Word.cum
    have hwt : ((v n).atSide d).map Prod.snd = (w.atSide d).map Prod.snd := by
      cases d <;> cases s <;> first | exact hwt_s n | exact hwt_opp n
    have hz : ((v n).atSide d).map (fun m => decide (m.1 = 0)) = (w.atSide d).map (fun m => decide (m.1 = 0)) := by
      cases d <;> cases s <;> first | exact hzero_s n | exact hzero_opp n
    have hlen : ((v n).atSide d).length = (w.atSide d).length := by
      have := congrArg List.length hwt; simpa using this
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun i => ?_
    have h2 : (((v n).atSide d).get i).2 = ((w.atSide d).get (Fin.cast hlen i)).2 := by
      have := congrArg (fun l => l[i.1]?) hwt
      simp only [List.getElem?_map, List.getElem?_eq_getElem i.2,
        List.getElem?_eq_getElem (show i.1 < (w.atSide d).length from hlen ▸ i.2)] at this
      exact Option.some.inj this
    have h1 : decide ((((v n).atSide d).get i).1 = 0) = decide (((w.atSide d).get (Fin.cast hlen i)).1 = 0) := by
      have := congrArg (fun l => l[i.1]?) hz
      simp only [List.getElem?_map, List.getElem?_eq_getElem i.2,
        List.getElem?_eq_getElem (show i.1 < (w.atSide d).length from hlen ▸ i.2)] at this
      exact Option.some.inj this
    have hiff : |(((v n).atSide d).get i).1| ≤ 0 ↔ |((w.atSide d).get (Fin.cast hlen i)).1| ≤ 0 := by
      simp only [abs_nonpos_iff]; exact decide_eq_decide.1 h1
    simp only [hiff, h2]
  -- Helper: `foldl (fun acc m => acc + m.2) 0 l` depends only on `l.map Prod.snd`!
  have hfold_eq : ∀ (l₁ l₂ : List (ℝ × ℝ)), l₁.map Prod.snd = l₂.map Prod.snd →
      l₁.foldl (fun acc m => acc + m.2) 0 = l₂.foldl (fun acc m => acc + m.2) 0 := by
    intro l₁ l₂ h
    have hg : ∀ (a : ℝ) (x y : List (ℝ × ℝ)), x.map Prod.snd = y.map Prod.snd →
        x.foldl (fun acc m => acc + m.2) a = y.foldl (fun acc m => acc + m.2) a := by
      intro a x; induction x generalizing a with
      | nil => intro y hy; cases y; rfl; simp at hy
      | cons p xs ih =>
        intro y hy; cases y with
        | nil => simp at hy
        | cons q ys =>
          simp only [List.map_cons, List.cons.injEq] at hy
          simp only [List.foldl_cons, hy.1]; exact ih _ ys hy.2
    exact hg 0 l₁ l₂ h
  -- Helper: filtering by a general predicate preserves `map f` when both `map f` and `map p` match!
  have hfilt_gen : ∀ {β : Type} (f : ℝ × ℝ → β) (p₁ p₂ : ℝ × ℝ → Bool) (l₁ l₂ : List (ℝ × ℝ)),
      l₁.map f = l₂.map f → l₁.map p₁ = l₂.map p₂ →
      (l₁.filter p₁).map f = (l₂.filter p₂).map f := by
    intro β f p₁ p₂ l₁; induction l₁ with
    | nil => intro l₂ h _; cases l₂; rfl; simp at h
    | cons p xs ih =>
      intro l₂ h1 h2; cases l₂ with
      | nil => simp at h1
      | cons q ys =>
        simp only [List.map_cons, List.cons.injEq] at h1 h2
        simp only [List.filter_cons, h2.1]
        split_ifs
        · simp only [List.map_cons, h1.1, ih ys h1.2 h2.2]
        · exact ih ys h1.2 h2.2
  have hneqy_opp : ∀ n, (((v n).atSide s.opp).reverse.map fun m => decide (m.1 ≠ yn n)) =
      ((w.atSide s.opp).reverse.map fun m => decide (m.1 ≠ y₀)) := fun n => by
    have h := congrArg (List.map (fun b => !b)) (congrArg List.reverse (heqy n))
    simp only [List.map_reverse, List.map_map, Function.comp_def] at h
    simpa [Bool.not_eq_true'] using h
  have hbef_wt : ∀ n, ((((v n).atSide s.opp).reverse.filter fun m => decide (m.1 ≠ yn n)).map Prod.snd) =
      (((w.atSide s.opp).reverse.filter fun m => decide (m.1 ≠ y₀)).map Prod.snd) := fun n =>
    hfilt_gen Prod.snd _ _ _ _ (by rw [List.map_reverse, List.map_reverse, hwt_opp n]) (hneqy_opp n)
  have hbef_z : ∀ n, ((((v n).atSide s.opp).reverse.filter fun m => decide (m.1 ≠ yn n)).map fun m => decide (m.1 = 0)) =
      (((w.atSide s.opp).reverse.filter fun m => decide (m.1 ≠ y₀)).map fun m => decide (m.1 = 0)) := fun n =>
    hfilt_gen (fun m => decide (m.1 = 0)) _ _ _ _ (by rw [List.map_reverse, List.map_reverse, hzero_opp n]) (hneqy_opp n)
  -- Helper: filtering by `(m.1 ≠ 0)` preserves `map Prod.snd` when both `map Prod.snd` and `map (decide (·.1 = 0))` match!
  have hfilt_eq : ∀ (l₁ l₂ : List (ℝ × ℝ)), l₁.map Prod.snd = l₂.map Prod.snd →
      l₁.map (fun m => decide (m.1 = 0)) = l₂.map (fun m => decide (m.1 = 0)) →
      (l₁.filter (fun m => decide (m.1 ≠ 0))).map Prod.snd = (l₂.filter (fun m => decide (m.1 ≠ 0))).map Prod.snd :=
    fun l₁ l₂ h1 h2 => hfilt_gen Prod.snd _ _ l₁ l₂ h1 (by
      have := congrArg (List.map (fun b => !b)) h2
      simpa [List.map_map, Function.comp_def] using this)
  have hfilt2_eq : ∀ (l₁ l₂ : List (ℝ × ℝ)), l₁.map Prod.snd = l₂.map Prod.snd →
      (l₁.filter (fun p => decide (p.2 ≠ 0))).map Prod.snd = (l₂.filter (fun p => decide (p.2 ≠ 0))).map Prod.snd :=
    fun l₁ l₂ h => hfilt_gen Prod.snd _ _ l₁ l₂ h (by
      have := congrArg (List.map (fun r : ℝ => decide (r ≠ 0))) h
      simpa [List.map_map, Function.comp_def] using this)
  refine ⟨hval₀, fun n => ⟨hvaln n, ?_, ?_⟩, fun i => ?_⟩
  · unfold canonRemConnect
    by_cases hyz : y₀ = 0
    · simp [hyz, (hy0 n).2 hyz, hcum0 n s]
    · have hynz : yn n ≠ 0 := fun h => hyz ((hy0 n).1 h)
      simp only [hyz, hynz, ↓reduceIte]
      congr 1; exact hfold_eq _ _ (hbef_wt n)
  · unfold canonRemConnect
    by_cases hyz : y₀ = 0
    · simp [hyz, (hy0 n).2 hyz]
    · have hynz : yn n ≠ 0 := fun h => hyz ((hy0 n).1 h)
      simp only [hyz, hynz, ↓reduceIte]
      apply hfilt2_eq
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def, hcum0 n s, hcum0 n s.opp]
      congr 1; exact hfilt_eq _ _ (hbef_wt n) (hbef_z n)
  · -- Convergence of step position `i`: each kept entry comes from a fixed index in `w.atSide s.opp` (or `0`)!
    unfold canonRemConnect
    by_cases hyz : y₀ = 0
    · have hynz : ∀ n, yn n = 0 := fun n => (hy0 n).2 hyz
      simp [hyz, hynz]; exact tendsto_const_nhds
    · have hynz : ∀ n, yn n ≠ 0 := fun n h => hyz ((hy0 n).1 h)
      simp only [hyz, hynz, ↓reduceIte]
      have hlam'_tend : Tendsto (fun n => if 0 < lamn n then lamn n else 1) atTop (𝓝 (if 0 < lam then lam else 1)) := by
        rw [if_pos hlam]
        exact hl.congr' ((hl.eventually (Ioi_mem_nhds hlam)).mono fun n hn => by rw [if_pos hn])
      have hlam'_pos : 0 < if 0 < lam then lam else 1 := by rw [if_pos hlam]; exact hlam
      have hfilt_tend : ∀ (p_n : ℕ → ℝ × ℝ → Bool) (p₀ : ℝ × ℝ → Bool) (f_n : ℕ → List (ℝ × ℝ)) (f₀ : List (ℝ × ℝ)),
          (∀ n, (f_n n).length = f₀.length) →
          (∀ n (k : Fin f₀.length), p_n n ((f_n n).get (Fin.cast (‹∀ n, (f_n n).length = f₀.length› n).symm k)) = p₀ (f₀.get k)) →
          (∀ k : Fin f₀.length, Tendsto (fun n => ((f_n n).get (Fin.cast (‹∀ n, (f_n n).length = f₀.length› n).symm k)).1)
            atTop (𝓝 (f₀.get k).1)) →
          ∀ j : ℕ, Tendsto (fun n => (((f_n n).filter (p_n n)).getD j (0, 0)).1) atTop (𝓝 (((f₀.filter p₀).getD j (0, 0)).1)) := by
        intro p_n p₀ f_n f₀ hlen hp ht
        induction f₀ generalizing f_n with
        | nil =>
          intro j
          have heq : ∀ n, f_n n = [] := fun n => List.eq_nil_of_length_eq_zero (hlen n)
          simp only [heq]; exact tendsto_const_nhds
        | cons x xs ih =>
          have hcons : ∀ n, ∃ y ys, f_n n = y :: ys := fun n =>
            List.exists_cons_of_length_pos (by rw [hlen n]; simp)
          choose y ys hyys using hcons
          have hlen' : ∀ n, (ys n).length = xs.length := fun n => by
            have := hlen n; rw [hyys n, List.length_cons, List.length_cons] at this; omega
          have hp0 : ∀ n, p_n n (y n) = p₀ x := fun n => by
            have := hp n ⟨0, by simp⟩; simpa [hyys n] using this
          have hp' : ∀ n (k : Fin xs.length), p_n n ((ys n).get (Fin.cast (hlen' n).symm k)) = p₀ (xs.get k) := fun n k => by
            have := hp n ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩; simpa [hyys n] using this
          have ht0 : Tendsto (fun n => (y n).1) atTop (𝓝 x.1) := by
            have := ht ⟨0, by simp⟩; simpa [hyys] using this
          have ht' : ∀ k : Fin xs.length, Tendsto (fun n => ((ys n).get (Fin.cast (hlen' n).symm k)).1) atTop (𝓝 (xs.get k).1) := fun k => by
            have := ht ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩; simpa [hyys] using this
          intro j
          simp only [hyys, List.filter_cons, hp0]
          by_cases hpx : p₀ x = true
          · simp only [hpx, ↓reduceIte]
            cases j with
            | zero => simpa using ht0
            | succ j' => simpa using ih ys hlen' hp' ht' j'
          · simp only [hpx, Bool.false_eq_true, ↓reduceIte]
            exact ih ys hlen' hp' ht' j
      have hlen_opp : ∀ n, ((v n).atSide s.opp).length = (w.atSide s.opp).length := fun n => by
        have := congrArg List.length (hwt_opp n); simpa using this
      let revN : ℕ → List (ℝ × ℝ) := fun n => ((v n).atSide s.opp).reverse
      let rev0 : List (ℝ × ℝ) := (w.atSide s.opp).reverse
      have hlen_rev : ∀ n, (revN n).length = rev0.length := fun n => by simp [revN, rev0, hlen_opp n]
      have hrev_t : ∀ k : Fin rev0.length,
          Tendsto (fun n => ((revN n).get (Fin.cast (hlen_rev n).symm k)).1) atTop (𝓝 (rev0.get k).1) := fun k => by
        have hk_orig : (w.atSide s.opp).length - 1 - k.1 < (w.atSide s.opp).length := by
          have := k.2; simp only [rev0, List.length_reverse] at this; omega
        have heq0 : (rev0.get k).1 = position w s.opp ((w.atSide s.opp).length - 1 - k.1) := by
          simp only [rev0, position, List.get_eq_getElem, List.getElem_reverse,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_orig, Option.getD_some]
        have heqn : ∀ n, ((revN n).get (Fin.cast (hlen_rev n).symm k)).1 =
            position (v n) s.opp ((w.atSide s.opp).length - 1 - k.1) := fun n => by
          have hkn : (w.atSide s.opp).length - 1 - k.1 < ((v n).atSide s.opp).length := (hlen_opp n).symm ▸ hk_orig
          simp only [revN, position, List.get_eq_getElem, List.getElem_reverse, Fin.val_cast,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkn, Option.getD_some, hlen_opp n]
        simp only [heq0, heqn]; exact hpos s.opp _
      let baseN : ℕ → List (ℝ × ℝ) := fun n => (revN n).filter (fun m => decide (m.1 ≠ yn n))
      let base0 : List (ℝ × ℝ) := rev0.filter (fun m => decide (m.1 ≠ y₀))
      have hlen_base : ∀ n, (baseN n).length = base0.length := fun n => by
        have := congrArg List.length (hbef_wt n); simpa [baseN, base0, revN, rev0] using this
      have hrev_p : ∀ n (k : Fin rev0.length),
          decide (((revN n).get (Fin.cast (hlen_rev n).symm k)).1 ≠ yn n) = decide ((rev0.get k).1 ≠ y₀) := fun n k => by
        have := congrArg (fun l => l[k.1]?) (hneqy_opp n)
        simp only [List.getElem?_map, List.getElem?_eq_getElem (show k.1 < (revN n).length from (hlen_rev n).symm ▸ k.2),
          List.getElem?_eq_getElem k.2] at this
        exact Option.some.inj this
      have hbase_t_all := hfilt_tend (fun n m => decide (m.1 ≠ yn n)) (fun m => decide (m.1 ≠ y₀)) revN rev0 hlen_rev hrev_p hrev_t
      have hbase_t : ∀ k : Fin base0.length,
          Tendsto (fun n => ((baseN n).get (Fin.cast (hlen_base n).symm k)).1) atTop (𝓝 (base0.get k).1) := fun k => by
        have h0 : (base0.get k).1 = (base0.getD k.1 (0, 0)).1 := by
          simp [List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.2]
        have hn : ∀ n, ((baseN n).get (Fin.cast (hlen_base n).symm k)).1 = ((baseN n).getD k.1 (0, 0)).1 := fun n => by
          have hk' : k.1 < (baseN n).length := (hlen_base n).symm ▸ k.2
          simp [List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
        simp only [h0, hn]; exact hbase_t_all k.1
      have hbase_z : ∀ n (k : Fin base0.length),
          decide (((baseN n).get (Fin.cast (hlen_base n).symm k)).1 ≠ 0) = decide ((base0.get k).1 ≠ 0) := fun n k => by
        have := congrArg (fun l => l[k.1]?) (hbef_z n)
        simp only [List.getElem?_map, List.getElem?_eq_getElem (show k.1 < (baseN n).length from (hlen_base n).symm ▸ k.2),
          List.getElem?_eq_getElem k.2] at this
        have h1 := decide_eq_decide.1 (Option.some.inj this)
        by_cases h0 : (base0.get k).1 = 0 <;> simp [h0, h1.1, h1.2]
      have hinner_t := hfilt_tend (fun _ m => decide (m.1 ≠ 0)) (fun m => decide (m.1 ≠ 0)) baseN base0 hlen_base hbase_z hbase_t
      let rawN : ℕ → List (ℝ × ℝ) := fun n =>
        ((baseN n).filter (fun m => decide (m.1 ≠ 0)) |>.map fun m =>
          (s.sign * (m.1 - yn n) / (if 0 < lamn n then lamn n else 1), m.2)) ++
        [(s.sign * (0 - yn n) / (if 0 < lamn n then lamn n else 1), 2 + (v n).cum s 0 + (v n).cum s.opp 0)]
      let raw0 : List (ℝ × ℝ) :=
        (base0.filter (fun m => decide (m.1 ≠ 0)) |>.map fun m =>
          (s.sign * (m.1 - y₀) / (if 0 < lam then lam else 1), m.2)) ++
        [(s.sign * (0 - y₀) / (if 0 < lam then lam else 1), 2 + w.cum s 0 + w.cum s.opp 0)]
      have hraw_wt : ∀ n, (rawN n).map Prod.snd = raw0.map Prod.snd := fun n => by
        simp only [rawN, raw0, List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def, hcum0 n s, hcum0 n s.opp]
        congr 1; exact hfilt_eq (baseN n) base0 (hbef_wt n) (hbef_z n)
      have hlen_raw : ∀ n, (rawN n).length = raw0.length := fun n => by
        have := congrArg List.length (hraw_wt n); simpa using this
      have hraw_p : ∀ n (k : Fin raw0.length),
          decide (((rawN n).get (Fin.cast (hlen_raw n).symm k)).2 ≠ 0) = decide ((raw0.get k).2 ≠ 0) := fun n k => by
        have := congrArg (fun l => l[k.1]?) (hraw_wt n)
        simp only [List.getElem?_map, List.getElem?_eq_getElem (show k.1 < (rawN n).length from (hlen_raw n).symm ▸ k.2),
          List.getElem?_eq_getElem k.2] at this
        rw [Option.some.inj this]
      have hlen_in : ∀ n, ((baseN n).filter (fun m => decide (m.1 ≠ 0))).length =
          (base0.filter (fun m => decide (m.1 ≠ 0))).length := fun n => by
        have := congrArg List.length (hfilt_eq (baseN n) base0 (hbef_wt n) (hbef_z n))
        simpa using this
      have hraw_t : ∀ k : Fin raw0.length,
          Tendsto (fun n => ((rawN n).get (Fin.cast (hlen_raw n).symm k)).1) atTop (𝓝 (raw0.get k).1) := fun k => by
        by_cases hk : k.1 < (base0.filter (fun m => decide (m.1 ≠ 0))).length
        · have heq0 : (raw0.get k).1 = s.sign * (((base0.filter (fun m => decide (m.1 ≠ 0))).getD k.1 (0, 0)).1 - y₀) /
              (if 0 < lam then lam else 1) := by
            simp only [raw0, List.get_eq_getElem, List.getElem_append_left (by simpa using hk), List.getElem_map,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
          have heqn : ∀ n, ((rawN n).get (Fin.cast (hlen_raw n).symm k)).1 =
              s.sign * ((((baseN n).filter (fun m => decide (m.1 ≠ 0))).getD k.1 (0, 0)).1 - yn n) /
              (if 0 < lamn n then lamn n else 1) := fun n => by
            have hkn : k.1 < ((baseN n).filter (fun m => decide (m.1 ≠ 0))).length := (hlen_in n).symm ▸ hk
            simp only [rawN, List.get_eq_getElem, Fin.val_cast, List.getElem_append_left (by simpa using hkn),
              List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkn, Option.getD_some]
          simp only [heq0, heqn]
          exact (((hinner_t k.1).sub hy).const_mul s.sign).div hlam'_tend hlam'_pos.ne'
        · have hk_eq : k.1 = (base0.filter (fun m => decide (m.1 ≠ 0))).length := by
            have := k.2; simp only [raw0, List.length_append, List.length_map, List.length_singleton] at this; omega
          have heq0 : (raw0.get k).1 = s.sign * (0 - y₀) / (if 0 < lam then lam else 1) := by
            simp only [raw0, List.get_eq_getElem, List.getElem_append_right (by simp [hk_eq])]
            have h0 : k.1 - (List.map (fun m : ℝ × ℝ => (s.sign * (m.1 - y₀) / if 0 < lam then lam else 1, m.2))
                (List.filter (fun m => decide (m.1 ≠ 0)) base0)).length = 0 := by simp [hk_eq]
            simp [h0]
          have heqn : ∀ n, ((rawN n).get (Fin.cast (hlen_raw n).symm k)).1 =
              s.sign * (0 - yn n) / (if 0 < lamn n then lamn n else 1) := fun n => by
            have hkn : k.1 = ((baseN n).filter (fun m => decide (m.1 ≠ 0))).length := hk_eq.trans (hlen_in n).symm
            simp only [rawN, List.get_eq_getElem, Fin.val_cast, List.getElem_append_right (by simp [hkn])]
            have h0 : k.1 - (List.map (fun m : ℝ × ℝ => (s.sign * (m.1 - yn n) / if 0 < lamn n then lamn n else 1, m.2))
                (List.filter (fun m => decide (m.1 ≠ 0)) (baseN n))).length = 0 := by simp [hkn]
            simp [h0]
          simp only [heq0, heqn]
          exact ((tendsto_const_nhds.sub hy).const_mul s.sign).div hlam'_tend hlam'_pos.ne'
      exact hfilt_tend (fun _ p => decide (p.2 ≠ 0)) (fun p => decide (p.2 ≠ 0)) rawN raw0 hlen_raw hraw_p hraw_t i

/-- Analogue of `canonRemConnect_moving` for `canonRemActive` after `c`-cancellation onto fixed `qa`:
returns identical `bottom`, identical `steps.map Prod.snd`, and converging step positions! -/
theorem canonRemActive_moving_of_pullback {s : Side} {w : Word} {v : ℕ → Word}
    {qa : C(N42_1ChartRead.K, Sph)} {dn : ℕ → ℝ≥0} {yF y₀ lam : ℝ} {yFn yn lamn : ℕ → ℝ}
    {rem₀ : Wall} {remn : ℕ → Wall}
    (hrem₀ : rem₀ =
      (let opp := w.atSide s.opp
       if yF = 0 then ⟨0, []⟩
       else
         let before := opp.reverse.filter (fun m => decide (m.1 ≠ yF))
         let inner := before.filter (fun m => decide (m.1 ≠ 0))
         let bot := -(before.foldl (fun acc m => acc + m.2) 0)
         let zeroJump := w.cum s.opp 0
         let rawSteps : List (ℝ × ℝ) :=
           (inner.map fun m => (s.sign * (realInvOf (realPt m.1) qa - y₀) / lam, m.2)) ++
           [(s.sign * (0 - y₀) / lam, zeroJump)]
         ⟨bot, rawSteps.filter (fun p => decide (p.2 ≠ 0))⟩))
    (hremn : ∀ n, remn n =
      (let opp := (v n).atSide s.opp
       if yFn n = 0 then ⟨0, []⟩
       else
         let before := opp.reverse.filter (fun m => decide (m.1 ≠ yFn n))
         let inner := before.filter (fun m => decide (m.1 ≠ 0))
         let bot := -(before.foldl (fun acc m => acc + m.2) 0)
         let zeroJump := (v n).cum s.opp 0
         let rawSteps : List (ℝ × ℝ) :=
           (inner.map fun m => (s.sign * (realInvOf (realPt ((dn n : ℝ)⁻¹ * m.1)) qa - yn n) / lamn n, m.2)) ++
           [(s.sign * (0 - yn n) / lamn n, zeroJump)]
         ⟨bot, rawSteps.filter (fun p => decide (p.2 ≠ 0))⟩))
    (hpat : ∀ n, wordPat (v n) = wordPat w)
    (hpos : ∀ s' i, Tendsto (fun n => position (v n) s' i) atTop (𝓝 (position w s' i)))
    (hd : Tendsto (fun n => (dn n : ℝ)) atTop (𝓝 1))
    (hyF0 : ∀ n, yFn n = 0 ↔ yF = 0)
    (heqy : ∀ n, ((v n).atSide s.opp).map (fun m => decide (m.1 = yFn n)) =
      (w.atSide s.opp).map (fun m => decide (m.1 = yF)))
    (hy : Tendsto yn atTop (𝓝 y₀)) (hl : Tendsto lamn atTop (𝓝 lam)) (hlam : 0 < lam)
    (hpre_n : ∀ n, ∀ m ∈ ((v n).atSide s.opp).reverse.filter (fun m => decide (m.1 ≠ yFn n)), m.1 ≠ 0 →
      ∃ r : ℝ, qa ⟨realPt r, N4_5J.realPt_mem_closure _⟩ = realPt ((dn n : ℝ)⁻¹ * m.1))
    (hpre_0 : ∀ m ∈ (w.atSide s.opp).reverse.filter (fun m => decide (m.1 ≠ yF)), m.1 ≠ 0 →
      ∃ r : ℝ, qa ⟨realPt r, N4_5J.realPt_mem_closure _⟩ = realPt m.1)
    (hqa_inv : ∀ {mn : ℕ → ℝ} {m₀ : ℝ},
      (∀ n, ∃ r : ℝ, qa ⟨realPt r, N4_5J.realPt_mem_closure _⟩ = realPt (mn n)) →
      (∃ r : ℝ, qa ⟨realPt r, N4_5J.realPt_mem_closure _⟩ = realPt m₀) →
      Tendsto mn atTop (𝓝 m₀) →
      Tendsto (fun n => realInvOf (realPt (mn n)) qa) atTop (𝓝 (realInvOf (realPt m₀) qa))) :
    (∀ n, (remn n).bottom = rem₀.bottom) ∧
    (∀ n, (remn n).steps.map Prod.snd = rem₀.steps.map Prod.snd) ∧
    (∀ i, Tendsto (fun n => ((remn n).steps.getD i (0, 0)).1) atTop (𝓝 ((rem₀.steps.getD i (0, 0)).1))) := by
  have hwt_opp : ∀ n, ((v n).atSide s.opp).map Prod.snd = (w.atSide s.opp).map Prod.snd := fun n => by
    have h := hpat n; cases s <;> [exact congrArg (fun p => p.2.1) h; exact congrArg (fun p => p.1) h]
  have hzero_opp : ∀ n, ((v n).atSide s.opp).map (fun m => decide (m.1 = 0)) =
      (w.atSide s.opp).map (fun m => decide (m.1 = 0)) := fun n => by
    have h := hpat n; cases s <;> [exact congrArg (fun p => p.2.2.2) h; exact congrArg (fun p => p.2.2.1) h]
  have hcum0 : ∀ n, (v n).cum s.opp 0 = w.cum s.opp 0 := fun n => by
    unfold Word.cum
    have hlen : ((v n).atSide s.opp).length = (w.atSide s.opp).length := by
      have := congrArg List.length (hwt_opp n); simpa using this
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun i => ?_
    have h2 : (((v n).atSide s.opp).get i).2 = ((w.atSide s.opp).get (Fin.cast hlen i)).2 := by
      have := congrArg (fun l => l[i.1]?) (hwt_opp n)
      simp only [List.getElem?_map, List.getElem?_eq_getElem i.2,
        List.getElem?_eq_getElem (show i.1 < (w.atSide s.opp).length from hlen ▸ i.2)] at this
      exact Option.some.inj this
    have h1 : decide ((((v n).atSide s.opp).get i).1 = 0) = decide (((w.atSide s.opp).get (Fin.cast hlen i)).1 = 0) := by
      have := congrArg (fun l => l[i.1]?) (hzero_opp n)
      simp only [List.getElem?_map, List.getElem?_eq_getElem i.2,
        List.getElem?_eq_getElem (show i.1 < (w.atSide s.opp).length from hlen ▸ i.2)] at this
      exact Option.some.inj this
    have hiff : |(((v n).atSide s.opp).get i).1| ≤ 0 ↔ |((w.atSide s.opp).get (Fin.cast hlen i)).1| ≤ 0 := by
      simp only [abs_nonpos_iff]; exact decide_eq_decide.1 h1
    simp only [hiff, h2]
  have hfold_eq : ∀ (l₁ l₂ : List (ℝ × ℝ)), l₁.map Prod.snd = l₂.map Prod.snd →
      l₁.foldl (fun acc m => acc + m.2) 0 = l₂.foldl (fun acc m => acc + m.2) 0 := by
    intro l₁ l₂ h
    have hg : ∀ (a : ℝ) (x y : List (ℝ × ℝ)), x.map Prod.snd = y.map Prod.snd →
        x.foldl (fun acc m => acc + m.2) a = y.foldl (fun acc m => acc + m.2) a := by
      intro a x; induction x generalizing a with
      | nil => intro y hy; cases y; rfl; simp at hy
      | cons p xs ih =>
        intro y hy; cases y with
        | nil => simp at hy
        | cons q ys =>
          simp only [List.map_cons, List.cons.injEq] at hy
          simp only [List.foldl_cons, hy.1]; exact ih _ ys hy.2
    exact hg 0 l₁ l₂ h
  have hfilt_gen : ∀ {β : Type} (f : ℝ × ℝ → β) (p₁ p₂ : ℝ × ℝ → Bool) (l₁ l₂ : List (ℝ × ℝ)),
      l₁.map f = l₂.map f → l₁.map p₁ = l₂.map p₂ →
      (l₁.filter p₁).map f = (l₂.filter p₂).map f := by
    intro β f p₁ p₂ l₁; induction l₁ with
    | nil => intro l₂ h _; cases l₂; rfl; simp at h
    | cons p xs ih =>
      intro l₂ h1 h2; cases l₂ with
      | nil => simp at h1
      | cons q ys =>
        simp only [List.map_cons, List.cons.injEq] at h1 h2
        simp only [List.filter_cons, h2.1]
        split_ifs
        · simp only [List.map_cons, h1.1, ih ys h1.2 h2.2]
        · exact ih ys h1.2 h2.2
  have hneqy_opp : ∀ n, (((v n).atSide s.opp).reverse.map fun m => decide (m.1 ≠ yFn n)) =
      ((w.atSide s.opp).reverse.map fun m => decide (m.1 ≠ yF)) := fun n => by
    have h := congrArg (List.map (fun b => !b)) (congrArg List.reverse (heqy n))
    simp only [List.map_reverse, List.map_map, Function.comp_def] at h
    simpa [Bool.not_eq_true'] using h
  have hbef_wt : ∀ n, ((((v n).atSide s.opp).reverse.filter fun m => decide (m.1 ≠ yFn n)).map Prod.snd) =
      (((w.atSide s.opp).reverse.filter fun m => decide (m.1 ≠ yF)).map Prod.snd) := fun n =>
    hfilt_gen Prod.snd _ _ _ _ (by rw [List.map_reverse, List.map_reverse, hwt_opp n]) (hneqy_opp n)
  have hbef_z : ∀ n, ((((v n).atSide s.opp).reverse.filter fun m => decide (m.1 ≠ yFn n)).map fun m => decide (m.1 = 0)) =
      (((w.atSide s.opp).reverse.filter fun m => decide (m.1 ≠ yF)).map fun m => decide (m.1 = 0)) := fun n =>
    hfilt_gen (fun m => decide (m.1 = 0)) _ _ _ _ (by rw [List.map_reverse, List.map_reverse, hzero_opp n]) (hneqy_opp n)
  have hfilt_eq : ∀ (l₁ l₂ : List (ℝ × ℝ)), l₁.map Prod.snd = l₂.map Prod.snd →
      l₁.map (fun m => decide (m.1 = 0)) = l₂.map (fun m => decide (m.1 = 0)) →
      (l₁.filter (fun m => decide (m.1 ≠ 0))).map Prod.snd = (l₂.filter (fun m => decide (m.1 ≠ 0))).map Prod.snd :=
    fun l₁ l₂ h1 h2 => hfilt_gen Prod.snd _ _ l₁ l₂ h1 (by
      have := congrArg (List.map (fun b => !b)) h2
      simpa [List.map_map, Function.comp_def] using this)
  have hfilt2_eq : ∀ (l₁ l₂ : List (ℝ × ℝ)), l₁.map Prod.snd = l₂.map Prod.snd →
      (l₁.filter (fun p => decide (p.2 ≠ 0))).map Prod.snd = (l₂.filter (fun p => decide (p.2 ≠ 0))).map Prod.snd :=
    fun l₁ l₂ h => hfilt_gen Prod.snd _ _ l₁ l₂ h (by
      have := congrArg (List.map (fun r : ℝ => decide (r ≠ 0))) h
      simpa [List.map_map, Function.comp_def] using this)
  refine ⟨fun n => ?_, fun n => ?_, fun i => ?_⟩
  · rw [hrem₀, hremn n]
    by_cases hyz : yF = 0
    · simp [hyz, (hyF0 n).2 hyz]
    · have hynz : yFn n ≠ 0 := fun h => hyz ((hyF0 n).1 h)
      simp only [hyz, hynz, ↓reduceIte]
      congr 1; exact hfold_eq _ _ (hbef_wt n)
  · rw [hrem₀, hremn n]
    by_cases hyz : yF = 0
    · simp [hyz, (hyF0 n).2 hyz]
    · have hynz : yFn n ≠ 0 := fun h => hyz ((hyF0 n).1 h)
      simp only [hyz, hynz, ↓reduceIte]
      apply hfilt2_eq
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def, hcum0 n]
      congr 1; exact hfilt_eq _ _ (hbef_wt n) (hbef_z n)
  · rw [hrem₀]; simp only [hremn]
    by_cases hyz : yF = 0
    · have hynz : ∀ n, yFn n = 0 := fun n => (hyF0 n).2 hyz
      simp [hyz, hynz]; exact tendsto_const_nhds
    · have hynz : ∀ n, yFn n ≠ 0 := fun n h => hyz ((hyF0 n).1 h)
      simp only [hyz, hynz, ↓reduceIte]
      have hfilt_tend : ∀ (p_n : ℕ → ℝ × ℝ → Bool) (p₀ : ℝ × ℝ → Bool) (f_n : ℕ → List (ℝ × ℝ)) (f₀ : List (ℝ × ℝ)),
          (∀ n, (f_n n).length = f₀.length) →
          (∀ n (k : Fin f₀.length), p_n n ((f_n n).get (Fin.cast (‹∀ n, (f_n n).length = f₀.length› n).symm k)) = p₀ (f₀.get k)) →
          (∀ k : Fin f₀.length, Tendsto (fun n => ((f_n n).get (Fin.cast (‹∀ n, (f_n n).length = f₀.length› n).symm k)).1)
            atTop (𝓝 (f₀.get k).1)) →
          ∀ j : ℕ, Tendsto (fun n => (((f_n n).filter (p_n n)).getD j (0, 0)).1) atTop (𝓝 (((f₀.filter p₀).getD j (0, 0)).1)) := by
        intro p_n p₀ f_n f₀ hlen hp ht
        induction f₀ generalizing f_n with
        | nil =>
          intro j
          have heq : ∀ n, f_n n = [] := fun n => List.eq_nil_of_length_eq_zero (hlen n)
          simp only [heq]; exact tendsto_const_nhds
        | cons x xs ih =>
          have hcons : ∀ n, ∃ y ys, f_n n = y :: ys := fun n =>
            List.exists_cons_of_length_pos (by rw [hlen n]; simp)
          choose y ys hyys using hcons
          have hlen' : ∀ n, (ys n).length = xs.length := fun n => by
            have := hlen n; rw [hyys n, List.length_cons, List.length_cons] at this; omega
          have hp0 : ∀ n, p_n n (y n) = p₀ x := fun n => by
            have := hp n ⟨0, by simp⟩; simpa [hyys n] using this
          have hp' : ∀ n (k : Fin xs.length), p_n n ((ys n).get (Fin.cast (hlen' n).symm k)) = p₀ (xs.get k) := fun n k => by
            have := hp n ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩; simpa [hyys n] using this
          have ht0 : Tendsto (fun n => (y n).1) atTop (𝓝 x.1) := by
            have := ht ⟨0, by simp⟩; simpa [hyys] using this
          have ht' : ∀ k : Fin xs.length, Tendsto (fun n => ((ys n).get (Fin.cast (hlen' n).symm k)).1) atTop (𝓝 (xs.get k).1) := fun k => by
            have := ht ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩; simpa [hyys] using this
          intro j; simp only [hyys, List.filter_cons, hp0]
          by_cases hpx : p₀ x = true
          · simp only [hpx, ↓reduceIte]
            cases j with
            | zero => simpa using ht0
            | succ j' => simpa using ih ys hlen' hp' ht' j'
          · simp only [hpx, Bool.false_eq_true, ↓reduceIte]; exact ih ys hlen' hp' ht' j
      have hlen_opp : ∀ n, ((v n).atSide s.opp).length = (w.atSide s.opp).length := fun n => by
        have := congrArg List.length (hwt_opp n); simpa using this
      let revN : ℕ → List (ℝ × ℝ) := fun n => ((v n).atSide s.opp).reverse
      let rev0 : List (ℝ × ℝ) := (w.atSide s.opp).reverse
      have hlen_rev : ∀ n, (revN n).length = rev0.length := fun n => by simp [revN, rev0, hlen_opp n]
      have hrev_t : ∀ k : Fin rev0.length,
          Tendsto (fun n => ((revN n).get (Fin.cast (hlen_rev n).symm k)).1) atTop (𝓝 (rev0.get k).1) := fun k => by
        have hk_orig : (w.atSide s.opp).length - 1 - k.1 < (w.atSide s.opp).length := by
          have := k.2; simp only [rev0, List.length_reverse] at this; omega
        have heq0 : (rev0.get k).1 = position w s.opp ((w.atSide s.opp).length - 1 - k.1) := by
          simp only [rev0, position, List.get_eq_getElem, List.getElem_reverse,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_orig, Option.getD_some]
        have heqn : ∀ n, ((revN n).get (Fin.cast (hlen_rev n).symm k)).1 =
            position (v n) s.opp ((w.atSide s.opp).length - 1 - k.1) := fun n => by
          have hkn : (w.atSide s.opp).length - 1 - k.1 < ((v n).atSide s.opp).length := (hlen_opp n).symm ▸ hk_orig
          simp only [revN, position, List.get_eq_getElem, List.getElem_reverse, Fin.val_cast,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkn, Option.getD_some, hlen_opp n]
        simp only [heq0, heqn]; exact hpos s.opp _
      let baseN : ℕ → List (ℝ × ℝ) := fun n => (revN n).filter (fun m => decide (m.1 ≠ yFn n))
      let base0 : List (ℝ × ℝ) := rev0.filter (fun m => decide (m.1 ≠ yF))
      have hlen_base : ∀ n, (baseN n).length = base0.length := fun n => by
        have := congrArg List.length (hbef_wt n); simpa [baseN, base0, revN, rev0] using this
      have hrev_p : ∀ n (k : Fin rev0.length),
          decide (((revN n).get (Fin.cast (hlen_rev n).symm k)).1 ≠ yFn n) = decide ((rev0.get k).1 ≠ yF) := fun n k => by
        have := congrArg (fun l => l[k.1]?) (hneqy_opp n)
        simp only [List.getElem?_map, List.getElem?_eq_getElem (show k.1 < (revN n).length from (hlen_rev n).symm ▸ k.2),
          List.getElem?_eq_getElem k.2] at this
        exact Option.some.inj this
      have hbase_t_all := hfilt_tend (fun n m => decide (m.1 ≠ yFn n)) (fun m => decide (m.1 ≠ yF)) revN rev0 hlen_rev hrev_p hrev_t
      have hbase_t : ∀ k : Fin base0.length,
          Tendsto (fun n => ((baseN n).get (Fin.cast (hlen_base n).symm k)).1) atTop (𝓝 (base0.get k).1) := fun k => by
        have h0 : (base0.get k).1 = (base0.getD k.1 (0, 0)).1 := by
          simp [List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.2]
        have hn : ∀ n, ((baseN n).get (Fin.cast (hlen_base n).symm k)).1 = ((baseN n).getD k.1 (0, 0)).1 := fun n => by
          have hk' : k.1 < (baseN n).length := (hlen_base n).symm ▸ k.2
          simp [List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
        simp only [h0, hn]; exact hbase_t_all k.1
      have hbase_z : ∀ n (k : Fin base0.length),
          decide (((baseN n).get (Fin.cast (hlen_base n).symm k)).1 ≠ 0) = decide ((base0.get k).1 ≠ 0) := fun n k => by
        have := congrArg (fun l => l[k.1]?) (hbef_z n)
        simp only [List.getElem?_map, List.getElem?_eq_getElem (show k.1 < (baseN n).length from (hlen_base n).symm ▸ k.2),
          List.getElem?_eq_getElem k.2] at this
        have h1 := decide_eq_decide.1 (Option.some.inj this)
        by_cases h0 : (base0.get k).1 = 0 <;> simp [h0, h1.1, h1.2]
      have hinner_t := hfilt_tend (fun _ m => decide (m.1 ≠ 0)) (fun m => decide (m.1 ≠ 0)) baseN base0 hlen_base hbase_z hbase_t
      have hlen_in : ∀ n, ((baseN n).filter (fun m => decide (m.1 ≠ 0))).length =
          (base0.filter (fun m => decide (m.1 ≠ 0))).length := fun n => by
        have := congrArg List.length (hfilt_eq (baseN n) base0 (hbef_wt n) (hbef_z n))
        simpa using this
      let rawN : ℕ → List (ℝ × ℝ) := fun n =>
        ((baseN n).filter (fun m => decide (m.1 ≠ 0)) |>.map fun m =>
          (s.sign * (realInvOf (realPt ((dn n : ℝ)⁻¹ * m.1)) qa - yn n) / lamn n, m.2)) ++
        [(s.sign * (0 - yn n) / lamn n, (v n).cum s.opp 0)]
      let raw0 : List (ℝ × ℝ) :=
        (base0.filter (fun m => decide (m.1 ≠ 0)) |>.map fun m =>
          (s.sign * (realInvOf (realPt m.1) qa - y₀) / lam, m.2)) ++
        [(s.sign * (0 - y₀) / lam, w.cum s.opp 0)]
      have hraw_wt : ∀ n, (rawN n).map Prod.snd = raw0.map Prod.snd := fun n => by
        simp only [rawN, raw0, List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def, hcum0 n]
        congr 1; exact hfilt_eq (baseN n) base0 (hbef_wt n) (hbef_z n)
      have hlen_raw : ∀ n, (rawN n).length = raw0.length := fun n => by
        have := congrArg List.length (hraw_wt n); simpa using this
      have hraw_p : ∀ n (k : Fin raw0.length),
          decide (((rawN n).get (Fin.cast (hlen_raw n).symm k)).2 ≠ 0) = decide ((raw0.get k).2 ≠ 0) := fun n k => by
        have := congrArg (fun l => l[k.1]?) (hraw_wt n)
        simp only [List.getElem?_map, List.getElem?_eq_getElem (show k.1 < (rawN n).length from (hlen_raw n).symm ▸ k.2),
          List.getElem?_eq_getElem k.2] at this
        rw [Option.some.inj this]
      have hraw_t : ∀ k : Fin raw0.length,
          Tendsto (fun n => ((rawN n).get (Fin.cast (hlen_raw n).symm k)).1) atTop (𝓝 (raw0.get k).1) := fun k => by
        by_cases hk : k.1 < (base0.filter (fun m => decide (m.1 ≠ 0))).length
        · have heq0 : (raw0.get k).1 = s.sign * (realInvOf (realPt (((base0.filter (fun m => decide (m.1 ≠ 0))).getD k.1 (0, 0)).1)) qa - y₀) / lam := by
            simp only [raw0, List.get_eq_getElem, List.getElem_append_left (by simpa using hk), List.getElem_map,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
          have heqn : ∀ n, ((rawN n).get (Fin.cast (hlen_raw n).symm k)).1 =
              s.sign * (realInvOf (realPt ((dn n : ℝ)⁻¹ * (((baseN n).filter (fun m => decide (m.1 ≠ 0))).getD k.1 (0, 0)).1)) qa - yn n) / lamn n := fun n => by
            have hkn : k.1 < ((baseN n).filter (fun m => decide (m.1 ≠ 0))).length := (hlen_in n).symm ▸ hk
            simp only [rawN, List.get_eq_getElem, Fin.val_cast, List.getElem_append_left (by simpa using hkn),
              List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkn, Option.getD_some]
          simp only [heq0, heqn]
          have hmt : Tendsto (fun n => (dn n : ℝ)⁻¹ * (((baseN n).filter (fun m => decide (m.1 ≠ 0))).getD k.1 (0, 0)).1) atTop
              (𝓝 (((base0.filter (fun m => decide (m.1 ≠ 0))).getD k.1 (0, 0)).1)) := by
            simpa using (hd.inv₀ one_ne_zero).mul (hinner_t k.1)
          have hinv_t := hqa_inv (fun n => by
            have hkn : k.1 < ((baseN n).filter (fun m => decide (m.1 ≠ 0))).length := (hlen_in n).symm ▸ hk
            have hm := List.getElem_mem hkn
            have hget : (((baseN n).filter (fun m => decide (m.1 ≠ 0))).getD k.1 (0, 0)) =
                ((baseN n).filter (fun m => decide (m.1 ≠ 0)))[k.1] := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkn]
            rw [hget]; exact hpre_n n _ (List.mem_filter.1 hm).1 (of_decide_eq_true (List.mem_filter.1 hm).2))
            (by
              have hm := List.getElem_mem hk
              have hget : ((base0.filter (fun m => decide (m.1 ≠ 0))).getD k.1 (0, 0)) =
                  (base0.filter (fun m => decide (m.1 ≠ 0)))[k.1] := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
              rw [hget]; exact hpre_0 _ (List.mem_filter.1 hm).1 (of_decide_eq_true (List.mem_filter.1 hm).2)) hmt
          exact ((hinv_t.sub hy).const_mul s.sign).div hl hlam.ne'
        · have hk_eq : k.1 = (base0.filter (fun m => decide (m.1 ≠ 0))).length := by
            have := k.2; simp only [raw0, List.length_append, List.length_map, List.length_singleton] at this; omega
          have heq0 : (raw0.get k).1 = s.sign * (0 - y₀) / lam := by
            simp only [raw0, List.get_eq_getElem, List.getElem_append_right (by simp [hk_eq])]
            have h0 : k.1 - (List.map (fun m : ℝ × ℝ => (s.sign * (realInvOf (realPt m.1) qa - y₀) / lam, m.2))
                (List.filter (fun m => decide (m.1 ≠ 0)) base0)).length = 0 := by simp [hk_eq]
            simp [h0]
          have heqn : ∀ n, ((rawN n).get (Fin.cast (hlen_raw n).symm k)).1 =
              s.sign * (0 - yn n) / lamn n := fun n => by
            have hkn : k.1 = ((baseN n).filter (fun m => decide (m.1 ≠ 0))).length := hk_eq.trans (hlen_in n).symm
            simp only [rawN, List.get_eq_getElem, Fin.val_cast, List.getElem_append_right (by simp [hkn])]
            have h0 : k.1 - (List.map (fun m : ℝ × ℝ => (s.sign * (realInvOf (realPt ((dn n : ℝ)⁻¹ * m.1)) qa - yn n) / lamn n, m.2))
                (List.filter (fun m => decide (m.1 ≠ 0)) (baseN n))).length = 0 := by simp [hkn]
            simp [h0]
          simp only [heq0, heqn]
          exact ((tendsto_const_nhds.sub hy).const_mul s.sign).div hl hlam.ne'
      exact hfilt_tend (fun _ p => decide (p.2 ≠ 0)) (fun p => decide (p.2 ≠ 0)) rawN raw0 hlen_raw hraw_p hraw_t i

/-- General convergence of words along a pass (allows inactive connect steps where `¬ w.ready`). -/
def MovingWords (w : Word) (v : ℕ → Word) : Prop :=
  (∀ n s, ((v n).atSide s).map Prod.snd = (w.atSide s).map Prod.snd) ∧
  (∀ n s i, position w s i = 0 ↔ position (v n) s i = 0) ∧
  ∀ s i, Tendsto (fun n => position (v n) s i) atTop (𝓝 (position w s i))

theorem movingWords_passWord {k : ℝ} (s : Side) {u : Wall} {v : ℕ → Wall} (hm : WallMoving u v) :
    MovingWords (passWord k s u) (fun n => passWord k s (v n)) ∧
    ∀ x, ¬ SplitAt (passWord k s u) (fun n => passWord k s (v n)) x := by
  have hlen : ∀ n, (v n).steps.length = u.steps.length := fun n => by
    have := congrArg List.length (hm.2.1 n).2.2; simpa using this
  have hpos_tend : ∀ i, Tendsto (fun n => ((v n).steps.getD i (0, 0)).1) atTop (𝓝 ((u.steps.getD i (0, 0)).1)) :=
    hm.2.2
  -- Helper: for any valid wall `w`, `(w.change (fun x => -2 + x)).steps = w.steps` (same jumps!).
  have hchange_eq : ∀ {w : Wall}, w.valid → (w.change fun x => -2 + x).steps = w.steps := fun {w} hw => by
    unfold Wall.change; refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_map]
    have hvp : w.val (w.steps[i]).1 - w.prior (w.steps[i]).1 = (w.steps[i]).2 := by
      unfold Wall.val Wall.prior
      have hsub : (w.bottom + ∑ j : w.Idx, if w.pos j ≤ (w.steps[i]).1 then w.diff j else 0) -
          (w.bottom + ∑ j : w.Idx, if w.pos j < (w.steps[i]).1 then w.diff j else 0) =
          ∑ j : w.Idx, ((if w.pos j ≤ (w.steps[i]).1 then w.diff j else 0) -
            (if w.pos j < (w.steps[i]).1 then w.diff j else 0)) := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      rw [hsub, Finset.sum_eq_single ⟨i, hi2⟩]
      · simp [Wall.pos, Wall.diff, List.get_eq_getElem]
      · intro j _ hj
        have hne : w.pos j ≠ (w.steps[i]).1 := fun heq => hj (hw.1.injective heq)
        by_cases hlt : w.pos j < (w.steps[i]).1
        · simp [hlt, hlt.le]
        · have hnl : ¬ w.pos j ≤ (w.steps[i]).1 := fun hle => hlt (lt_of_le_of_ne hle hne)
          simp [hlt, hnl]
      · intro h; exact (h (Finset.mem_univ _)).elim
    exact Prod.ext rfl (by linarith)
  refine ⟨⟨fun n s' => ?_, fun n s' i => ?_, fun s' i => ?_⟩, fun x hx => ?_⟩
  · by_cases hs : s' = s
    · subst hs
      have hat : ∀ w : Wall, (passWord k s w).atSide s = (w.change fun x => -2 + x).marks s := fun w => by cases s <;> rfl
      rw [hat (v n), hat u]
      simp only [Wall.marks, hchange_eq (hm.2.1 n).1, hchange_eq hm.1, Wall.change, List.map_cons, List.map_map, (hm.2.1 n).2.1]
      congr 1; simpa [Function.comp_def] using (hm.2.1 n).2.2
    · have hat : ∀ w : Wall, (passWord k s w).atSide s' = [(0, avoid k)] := fun w => by
        cases s <;> cases s' <;> simp_all [passWord, Word.atSide]
      rw [hat (v n), hat u]
  · by_cases hs : s' = s
    · subst hs
      have hat : ∀ w : Wall, (passWord k s w).atSide s = (w.change fun x => -2 + x).marks s := fun w => by cases s <;> rfl
      unfold position; rw [hat u, hat (v n)]
      cases i with
      | zero => simp [Wall.marks, Wall.change]
      | succ j =>
        by_cases hj : j < u.steps.length
        · have hjv : j < (v n).steps.length := (hlen n).symm ▸ hj
          have hu_pos : 0 < ((u.steps[j]).1) := hm.1.2 ⟨j, hj⟩
          have hv_pos : 0 < (((v n).steps[j]).1) := (hm.2.1 n).1.2 ⟨j, hjv⟩
          have hs_ne : s.sign ≠ 0 := by cases s <;> norm_num [Side.sign]
          simp [Wall.marks, Wall.change, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
            List.getElem?_eq_getElem hjv, mul_ne_zero hs_ne hu_pos.ne', mul_ne_zero hs_ne hv_pos.ne']
        · have hjv : ¬ j < (v n).steps.length := (hlen n).symm ▸ hj
          simp [Wall.marks, Wall.change, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (not_lt.1 hj), List.getElem?_eq_none (not_lt.1 hjv)]
    · have hat : ∀ w : Wall, (passWord k s w).atSide s' = [(0, avoid k)] := fun w => by
        cases s <;> cases s' <;> simp_all [passWord, Word.atSide]
      unfold position; rw [hat u, hat (v n)]
  · by_cases hs : s' = s
    · subst hs
      have hat : ∀ w : Wall, (passWord k s w).atSide s = (w.change fun x => -2 + x).marks s := fun w => by cases s <;> rfl
      unfold position; simp only [hat]
      cases i with
      | zero => simpa [Wall.marks, Wall.change] using tendsto_const_nhds
      | succ j =>
        have heq : ∀ w : Wall, (((w.change fun x => -2 + x).marks s).getD (j + 1) (0, 0)).1 =
            s.sign * (w.steps.getD j (0, 0)).1 := fun w => by
          by_cases hj : j < w.steps.length
          · simp [Wall.marks, Wall.change, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
          · simp [Wall.marks, Wall.change, List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hj)]
        simp only [heq]; exact (hpos_tend j).const_mul s.sign
    · have hat : ∀ w : Wall, (passWord k s w).atSide s' = [(0, avoid k)] := fun w => by
        cases s <;> cases s' <;> simp_all [passWord, Word.atSide]
      unfold position; simp only [hat]; exact tendsto_const_nhds
  · obtain ⟨hx0, s', i, j, hi, hj, n, hne⟩ := hx
    by_cases hs : s' = s
    · subst hs
      have hat : ∀ w : Wall, (passWord k s w).atSide s = (w.change fun x => -2 + x).marks s := fun w => by cases s <;> rfl
      unfold position at hi hj hne; rw [hat u] at hi hj; rw [hat (v n)] at hne
      cases i with
      | zero => simp [Wall.marks, Wall.change] at hi; exact hx0 hi.symm
      | succ i' =>
        cases j with
        | zero => simp [Wall.marks, Wall.change] at hj; exact hx0 hj.symm
        | succ j' =>
          have hi'_lt : i' < u.steps.length := by
            by_contra h; simp [Wall.marks, Wall.change, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (not_lt.1 h)] at hi; exact hx0 hi.symm
          have hj'_lt : j' < u.steps.length := by
            by_contra h; simp [Wall.marks, Wall.change, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (not_lt.1 h)] at hj; exact hx0 hj.symm
          have hs_ne : s.sign ≠ 0 := by cases s <;> norm_num [Side.sign]
          have hpi : s.sign * u.pos ⟨i', hi'_lt⟩ = x := by
            simpa [Wall.marks, Wall.change, Wall.pos, List.get_eq_getElem,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'_lt] using hi
          have hpj : s.sign * u.pos ⟨j', hj'_lt⟩ = x := by
            simpa [Wall.marks, Wall.change, Wall.pos, List.get_eq_getElem,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj'_lt] using hj
          have heq_ij : i' = j' := congrArg Fin.val (hm.1.1.injective (mul_left_cancel₀ hs_ne (hpi.trans hpj.symm)))
          subst heq_ij; exact hne rfl
    · have hat : ∀ w : Wall, (passWord k s w).atSide s' = [(0, avoid k)] := fun w => by
        cases s <;> cases s' <;> simp_all [passWord, Word.atSide]
      unfold position at hi; rw [hat u] at hi
      cases i <;> simp at hi <;> exact hx0 hi.symm

end IGBlueprint.Lib.N8_1PassScale
