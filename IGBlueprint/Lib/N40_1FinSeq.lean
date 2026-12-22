import IGBlueprint.Lib.N40_1FinNext
import IGBlueprint.Lib.N42_1FinFibG

/-!
# Node 40.1: converging random states

A random state: a weight, marks, a conformal map with its additive term, and the field of the next strand.
Converging states stay converging, along a subsequence, after a constant time and a turn.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint IGBlueprint.Lib.N42_1Fin
open InteractingSLE.MartChar.RealFlow (rightImg)

/-! ### Eventual versions -/

theorem CV.congr_ev {E : Type} [TopologicalSpace E] {V : Set ℂ} {fn gn : ℕ → ℂ → E} {f : ℂ → E}
    (h : CV V fn f) (he : ∀ᶠ n in atTop, fn n = gn n) : CV V gn f := fun z hz => by
  refine (h z hz).congr' ?_
  filter_upwards [tendsto_fst.eventually he] with p hp
  rw [hp]

theorem pull_tendsto' {fn : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {An : ℕ → ℂ → ℝ} {A : ℂ → ℝ}
    (hn : ∀ᶠ n in atTop, Conf (fn n) ∧ ContinuousOn (An n) IGBlueprint.H) (hf : Conf f)
    (h : CV IGBlueprint.H fn f) (hA : CV IGBlueprint.H An A) (T : HField) (φ : HTest) :
    Tendsto (fun n => pullAdd hWin (fn n) (An n) T φ) atTop (𝓝 (pullAdd hWin f A T φ)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hn
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  have hs := tendsto_add_atTop_nat N
  exact pull_tendsto (fun n => (hN _ (Nat.le_add_left N n)).1) hf (h.tail hs)
    (fun n => (hN _ (Nat.le_add_left N n)).2) (hA.tail hs) T φ

theorem shift_shift (g : HField) (a b : ℝ) : shift (shift g a) b = shift g (a + b) := by
  ext φ
  rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply, N25_2Pin.shift_apply]
  ring

/-! ### One strand -/

section Strand

variable {k : ℝ} {w : Word} {a : Stage}

/-- The additive term of the active field. -/
def ad (k : ℝ) (a : Stage) (t : ℝ≥0) (z : ℂ) : ℝ := chi k * N37_3.logTerm a.toDrive.realDriver t z

theorem active_eq (a : Stage) (g : HField) (t : ℝ≥0) :
    a.active k g t = pullAdd hWin (a.unzip t) (ad k a t) g := rfl

theorem cont_ad (h : Reg w a) (t : ℝ≥0) : ContinuousOn (ad k a t) IGBlueprint.H :=
  continuousOn_const.mul (N37_3.continuousOn_logTerm h.drv h.drv0 t.coe_nonneg)

theorem conf_unzip (h : Reg w a) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) : Conf (a.unzip t) :=
  ⟨(h.unzip ht).2.1, (h.unzip ht).2.2.2, (h.unzip ht).2.2.1⟩

theorem conf_comp {f g : ℂ → ℂ} (hf : Conf f) (hg : Conf g) : Conf (f ∘ g) :=
  ⟨hf.hol.comp hg.hol hg.maps, hf.inj.comp hg.inj hg.maps, hf.maps.comp hg.maps⟩

/-- The active field of a pulled back and shifted field. -/
theorem active_pull (h : Reg w a) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) {G : ℂ → ℂ} {A : ℂ → ℝ}
    (hG : Conf G) (hA : ContinuousOn A IGBlueprint.H) (T : HField) (c d : ℝ) :
    shift (a.active k (shift (pullAdd hWin G A T) c) t) d =
      shift (pullAdd hWin (G ∘ a.unzip t) (fun z => A (a.unzip t z) + ad k a t z) T) (c + d) := by
  rw [active_shift h ht, shift_shift, active_eq,
    hG.pullAdd_comp (conf_unzip h ht) hA (cont_ad h t) T]

end Strand

/-! ### States -/

/-- A random state. -/
structure RS (Ω : Type) where
  κ : Ω → ℝ
  x : Ω → Mks
  G : Ω → ℂ → ℂ
  A : Ω → ℂ → ℝ
  g : Ω → HField

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The strand of a state. -/
def RS.st (S : RS Ω) (k δ : ℝ) (ρ : Side → List ℝ) (ω : Ω) : Stage := str k δ ρ (S.x ω, S.g ω)

/-- The state has the law of its word, and its field is the turned pull back of `h₀`. -/
structure RS.ok (P : Measure Ω) (h₀ : Ω → HField) (k δ : ℝ) (ρ : Side → List ℝ) (θ : ℝ) (S : RS Ω) :
    Prop where
  inp : Inp P k δ ρ S.κ S.x S.g
  map : ∀ᵐ ω ∂P, 0 < S.κ ω → Conf (S.G ω) ∧ ContinuousOn (S.A ω) IGBlueprint.H ∧
    S.g ω = shift (pullAdd hWin (S.G ω) (S.A ω) (h₀ ω)) (θ * chi k)

/-- The state after the time `q`, turned by `θ`. -/
def RS.next (S : RS Ω) (k δ : ℝ) (ρ : Side → List ℝ) (U : Set ℂ) (q : ℝ≥0) (θ : ℝ) : RS Ω where
  κ ω := S.κ ω * loc k δ ρ U q (Avh U q) (S.x ω, S.g ω)
  x ω := nx k δ ρ q (S.x ω, S.g ω)
  G ω := S.G ω ∘ (S.st k δ ρ ω).unzip q
  A ω z := S.A ω ((S.st k δ ρ ω).unzip q z) + ad k (S.st k δ ρ ω) q z
  g ω := ng k δ ρ q θ (S.x ω, S.g ω)

variable {P : Measure Ω} [IsProbabilityMeasure P] {h₀ : Ω → HField} {k δ θ : ℝ} {ρ : Side → List ℝ}
  {S : RS Ω} {U : Set ℂ}

omit mΩ in
/-- What a positive localized weight means. -/
theorem RS.next_pos (hU : IsOpen U) {ω : Ω} {q : ℝ≥0}
    (hr : 0 < S.κ ω → Reg (wd δ ρ (S.x ω)) (S.st k δ ρ ω) ∧ 0 < (S.st k δ ρ ω).life)
    (h : 0 < (S.next k δ ρ U q θ).κ ω) :
    0 < S.κ ω ∧ Reg (wd δ ρ (S.x ω)) (S.st k δ ρ ω) ∧ 0 < (S.st k δ ρ ω).life ∧
      (q : ℝ≥0∞) < (S.st k δ ρ ω).life ∧ 0 < ((S.st k δ ρ ω).η q).im := by
  have h1 : 0 < S.κ ω := pos_of_mul_pos_left h (loc_mem _ _ _).1
  have h2 := hr h1
  have h3 := (mem_Alv_Avh hU h2.1.cont).1 (loc_pos_iff.1 (pos_of_mul_pos_right h h1.le)).2
  exact ⟨h1, h2.1, h2.2, h3.1, h3.2.2⟩

theorem RS.ok.next (h : S.ok P h₀ k δ ρ θ) (hk : flowing k) (hδ : |δ| < 2) (hU : IsOpen U) (q : ℝ≥0)
    (θ' : ℝ) : (S.next k δ ρ U q (θ' - θ)).ok P h₀ k ((θ' - θ) * chi k / lam k) (sh δ ρ) θ' := by
  refine ⟨h.inp.next hk hδ hU q _, ?_⟩
  filter_upwards [h.map, h.inp.ae_reg hk hδ] with ω h1 h2 hpos
  obtain ⟨a1, a2, a3, a4, -⟩ := RS.next_pos (k := k) hU h2 hpos
  obtain ⟨b1, b2, b3⟩ := h1 a1
  refine ⟨conf_comp (f := S.G ω) (g := (S.st k δ ρ ω).unzip q) b1 (conf_unzip a2 a4.le), (b2.comp (conf_unzip a2 a4.le).hol.continuousOn
    (conf_unzip a2 a4.le).maps).add (cont_ad a2 q), ?_⟩
  refine (ng_eq (p := (S.x ω, S.g ω)) a2 a3 a4 (θ' - θ)).trans ?_
  have h3 := active_pull (k := k) a2 a4.le b1 b2 (h₀ ω) (θ * chi k) ((θ' - θ) * chi k)
  rw [← b3, ← add_mul, add_sub_cancel] at h3
  exact h3

/-- Converging states. -/
structure Sq (P : Measure Ω) (h₀ : Ω → HField) (k δ : ℝ) (ρ : Side → List ℝ) (θ : ℝ) (S : RS Ω)
    (Sn : ℕ → RS Ω) : Prop where
  ok0 : S.ok P h₀ k δ ρ θ
  okn : ∀ n, (Sn n).ok P h₀ k δ ρ θ
  ck : ∀ᵐ ω ∂P, Tendsto (fun n => (Sn n).κ ω) atTop (𝓝 (S.κ ω))
  cx : ∀ᵐ ω ∂P, 0 < S.κ ω → ∀ s i, Tendsto (fun n => (Sn n).x ω s i) atTop (𝓝 (S.x ω s i))
  cm : ∀ᵐ ω ∂P, 0 < S.κ ω → CV IGBlueprint.H (fun n => (Sn n).G ω) (S.G ω) ∧
    CV IGBlueprint.H (fun n => (Sn n).A ω) (S.A ω)

variable {Sn : ℕ → RS Ω}

omit [IsProbabilityMeasure P] in
theorem Sq.dat (h : Sq P h₀ k δ ρ θ S Sn) :
    Dat P k δ ρ S.κ S.x S.g (fun n => (Sn n).κ) (fun n => (Sn n).x) (fun n => (Sn n).g) := by
  refine ⟨h.ok0.inp, fun n => (h.okn n).inp, h.ck, h.cx, ?_⟩
  filter_upwards [h.ck, h.cm, h.ok0.map, ae_all_iff.2 fun n => (h.okn n).map] with ω h1 h2 h3 h4 hpos φ
  have h5 : ∀ᶠ n in atTop, 0 < (Sn n).κ ω := h1.eventually (lt_mem_nhds hpos)
  have h6 := pull_tendsto' (h5.mono fun n hn => ⟨(h4 n hn).1, (h4 n hn).2.1⟩) (h3 hpos).1 (h2 hpos).1
    (h2 hpos).2 (h₀ ω) φ
  rw [(h3 hpos).2.2, N25_2Pin.shift_apply]
  refine (h6.add_const _).congr' (h5.mono fun n hn => ?_)
  show _ = (Sn n).g ω φ
  rw [(h4 n hn).2.2, N25_2Pin.shift_apply]

/-! ### Convergence after a constant time -/

/-- The unzipping of converging strands. -/
theorem strand_conv {wn : ℕ → Word} {w : Word} {an : ℕ → Stage} {a : Stage} (h : Reg w a)
    (hn : ∀ᶠ n in atTop, Reg (wn n) (an n)) {q : ℝ≥0}
    (hc : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s ≤ q, |(an n).W s - a.W s| ≤ ε) :
    CV IGBlueprint.H (fun n => (an n).unzip q) (a.unzip q) ∧
      CV IGBlueprint.H (fun n => ad k (an n) q) (ad k a q) := by
  classical
  let bn : ℕ → ℝ → ℝ := fun n => if Reg (wn n) (an n) then (an n).toDrive.realDriver else a.toDrive.realDriver
  have h1 : ∀ n, Continuous (bn n) := fun n => by
    by_cases hr : Reg (wn n) (an n)
    · simp only [bn, hr, ite_true]; exact hr.drv
    · simp only [bn, hr, ite_false]; exact h.drv
  have h2 : ∀ n, bn n 0 = 0 := fun n => by
    by_cases hr : Reg (wn n) (an n)
    · simp only [bn, hr, ite_true]; exact hr.drv0
    · simp only [bn, hr, ite_false]; exact h.drv0
  have h3 : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s ∈ Icc (0 : ℝ) q, |bn n s - a.toDrive.realDriver s| ≤ ε :=
    fun ε hε => by
      filter_upwards [hc ε hε] with n hn' s hs
      by_cases hr : Reg (wn n) (an n)
      · simp only [bn, hr, ite_true]
        exact hn' s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2)
      · simp only [bn, hr, ite_false, sub_self, abs_zero]; exact hε.le
  have h4 := unz_drivers h.drv h.drv0 h1 h2 q.coe_nonneg h3
  have h5 : ∀ᶠ n in atTop, bn n = (an n).toDrive.realDriver := hn.mono fun n hr => by
    simp only [bn, hr, ite_true]
  refine ⟨h4.1.congr_ev (h5.mono fun n hn' => by rw [hn']; rfl), ?_⟩
  have h6 := h4.2.comp (Φ := fun r => chi k * r) (by fun_prop)
  exact h6.congr_ev (h5.mono fun n hn' => by rw [hn']; rfl)

/-- The positions of a turned word. -/
def po (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => x i

theorem len_left (x : Mks) : (wd δ ρ x).left.length = (ρ .left).length + 1 := by simp [wd, mk1]

theorem len_right (x : Mks) : (wd δ ρ x).right.length = (ρ .right).length + 1 := by simp [wd, mk1]

theorem xL_wd (x : Mks) (i : Fin (wd δ ρ x).left.length) : (wd δ ρ x).xL i = po (x .left) i := by
  obtain ⟨i, hi⟩ := i
  cases i with
  | zero => rfl
  | succ i => simp [Word.xL, wd, mk1, po]

theorem xR_wd (x : Mks) (i : Fin (wd δ ρ x).right.length) : (wd δ ρ x).xR i = po (x .right) i := by
  obtain ⟨i, hi⟩ := i
  cases i with
  | zero => rfl
  | succ i => simp [Word.xR, wd, mk1, po]

theorem po_tendsto {xn : ℕ → ℕ → ℝ} {x : ℕ → ℝ} (h : ∀ i, Tendsto (fun n => xn n i) atTop (𝓝 (x i)))
    (i : ℕ) : Tendsto (fun n => po (xn n) i) atTop (𝓝 (po x i)) := by
  cases i with
  | zero => exact tendsto_const_nhds
  | succ i => exact h i

theorem rightImg_tendsto {Wn : ℕ → ℝ → ℝ} {W : ℝ → ℝ} (hWn : ∀ᶠ n in atTop, Continuous (Wn n))
    (hW : Continuous W) {t : ℝ} (ht : 0 ≤ t)
    (hc : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s ∈ Icc 0 t, |Wn n s - W s| ≤ ε) {yn : ℕ → ℝ} {y : ℝ}
    (hy : Tendsto yn atTop (𝓝 y)) :
    Tendsto (fun n => rightImg (Wn n) (yn n) t) atTop (𝓝 (rightImg W y t)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h3 : (0 : ℝ) < ε / 3 := by positivity
  filter_upwards [hWn, hc _ h3, Metric.tendsto_nhds.1 hy _ h3] with n h1 h2 h4
  rw [Real.dist_eq] at h4 ⊢
  refine lt_of_le_of_lt (N8_2Fin.rightImg_near h1 hW ht h3.le h2 (yn n) y) ?_
  linarith

/-- The marks of converging strands. -/
theorem marks_conv {xn : ℕ → Mks} {x : Mks} {an : ℕ → Stage} {a : Stage} (h : Reg (wd δ ρ x) a)
    (hn : ∀ᶠ n in atTop, Reg (wd δ ρ (xn n)) (an n)) {q : ℝ≥0} (hq : (q : ℝ≥0∞) < a.life)
    (hqn : ∀ᶠ n in atTop, (q : ℝ≥0∞) < (an n).life)
    (hx : ∀ s i, Tendsto (fun n => xn n s i) atTop (𝓝 (x s i)))
    (hc : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s ≤ q, |(an n).W s - a.W s| ≤ ε) (s : Side) (i : ℕ) :
    Tendsto (fun n => ps ((an n).reword (wd δ ρ (xn n)) q) s i) atTop
      (𝓝 (ps (a.reword (wd δ ρ x) q) s i)) := by
  have hc' : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s ∈ Icc (0 : ℝ) q,
      |(an n).toDrive.realDriver s - a.toDrive.realDriver s| ≤ ε := fun ε hε => by
    filter_upwards [hc ε hε] with n hn' s hs
    exact hn' s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2)
  have hWq : Tendsto (fun n => (an n).W q) atTop (𝓝 (a.W q)) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hc _ (half_pos hε)] with n hn'
    rw [Real.dist_eq]
    exact (hn' q le_rfl).trans_lt (half_lt_self hε)
  cases s
  · by_cases hi : i < (ρ .left).length + 1
    · have h1 : i < (wd δ ρ x).left.length := by rwa [len_left]
      rw [ps_left a _ q ⟨i, h1⟩, left_img h.fr.1 h.tr hq, xL_wd]
      have h2 : ∀ᶠ n in atTop, -rightImg (fun s => -(an n).toDrive.realDriver s) (-po (xn n .left) i) q -
          (an n).W q = ps ((an n).reword (wd δ ρ (xn n)) q) .left i := by
        filter_upwards [hn, hqn] with n h3 h4
        have h5 : i < (wd δ ρ (xn n)).left.length := by rwa [len_left]
        rw [ps_left (an n) _ q ⟨i, h5⟩, left_img h3.fr.1 h3.tr h4, xL_wd]
      refine Tendsto.congr' h2 (Tendsto.sub ?_ hWq)
      refine (rightImg_tendsto (hn.mono fun n h3 => h3.drv.neg) h.drv.neg q.coe_nonneg (fun ε hε => ?_)
        (po_tendsto (hx .left) i).neg).neg
      filter_upwards [hc' ε hε] with n hn' s hs
      rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]
      exact hn' s hs
    · have h1 : ∀ (b : Stage) (y : Mks), ps (b.reword (wd δ ρ y) q) .left i = 0 := fun b y =>
        ps_out _ _ (by rw [length_left, len_left]; exact not_lt.1 hi)
      simp only [h1]
      exact tendsto_const_nhds
  · by_cases hi : i < (ρ .right).length + 1
    · have h1 : i < (wd δ ρ x).right.length := by rwa [len_right]
      rw [ps_right a _ q ⟨i, h1⟩, right_img h.fr.1 h.zero h.tr hq, xR_wd]
      have h2 : ∀ᶠ n in atTop, rightImg (an n).toDrive.realDriver (po (xn n .right) i) q -
          (an n).W q = ps ((an n).reword (wd δ ρ (xn n)) q) .right i := by
        filter_upwards [hn, hqn] with n h3 h4
        have h5 : i < (wd δ ρ (xn n)).right.length := by rwa [len_right]
        rw [ps_right (an n) _ q ⟨i, h5⟩, right_img h3.fr.1 h3.zero h3.tr h4, xR_wd]
      exact Tendsto.congr' h2 (Tendsto.sub (rightImg_tendsto (hn.mono fun n h3 => h3.drv) h.drv
        q.coe_nonneg hc' (po_tendsto (hx .right) i)) hWq)
    · have h1 : ∀ (b : Stage) (y : Mks), ps (b.reword (wd δ ρ y) q) .right i = 0 := fun b y =>
        ps_out _ _ (by rw [length_right, len_right]; exact not_lt.1 hi)
      simp only [h1]
      exact tendsto_const_nhds

/-! ### The next converging states -/

/-- **One constant time**: along a subsequence the localized next states converge, and so do the tips. -/
theorem Sq.next (h : Sq P h₀ k δ ρ θ S Sn) (hk : flowing k) (hδ : |δ| < 2) (hU : IsOpen U)
    (hne : Uᶜ.Nonempty) (q : ℝ≥0) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      (∀ θ', Sq P h₀ k ((θ' - θ) * chi k / lam k) (sh δ ρ) θ' (S.next k δ ρ U q (θ' - θ))
        fun n => (Sn (ns n)).next k δ ρ U q (θ' - θ)) ∧
      ∀ᵐ ω ∂P, 0 < (S.next k δ ρ U q 0).κ ω →
        Tendsto (fun n => (Sn (ns n)).G ω (((Sn (ns n)).st k δ ρ ω).η q)) atTop
          (𝓝 (S.G ω ((S.st k δ ρ ω).η q))) := by
  obtain ⟨ns, hns, h1, h2⟩ := h.dat.paths hk hδ hU hne q
  have hreg := h.ok0.inp.ae_reg hk hδ
  have hregn := ae_all_iff.2 fun n => (h.okn n).inp.ae_reg hk hδ
  refine ⟨ns, hns, fun θ' => ⟨h.ok0.next hk hδ hU q θ', fun n => (h.okn _).next hk hδ hU q θ', h1, ?_, ?_⟩, ?_⟩
  · filter_upwards [h1, h2, hreg, hregn, h.cx] with ω c1 c2 c3 c4 c5 hpos
    obtain ⟨a1, a2, a3, a4, -⟩ := RS.next_pos (k := k) hU c3 hpos
    have hev : ∀ᶠ n in atTop, 0 < ((Sn (ns n)).next k δ ρ U q (θ' - θ)).κ ω :=
      c1.eventually (lt_mem_nhds hpos)
    have hev' := hev.mono fun n hn => RS.next_pos (k := k) hU (c4 (ns n)) hn
    intro s i
    show Tendsto (fun n => nx k δ ρ q ((Sn (ns n)).x ω, (Sn (ns n)).g ω) s i) atTop
      (𝓝 (nx k δ ρ q (S.x ω, S.g ω) s i))
    rw [nx_eq (p := (S.x ω, S.g ω)) a2 a3 a4]
    refine Tendsto.congr' ?_ (marks_conv (xn := fun n => (Sn (ns n)).x ω)
      (an := fun n => (Sn (ns n)).st k δ ρ ω) (a := S.st k δ ρ ω) a2 (hev'.mono fun n hn => hn.2.1) a4
      (hev'.mono fun n hn => hn.2.2.2.1) (fun s i => (c5 a1 s i).comp hns.tendsto_atTop) (c2 hpos).1 s i)
    filter_upwards [hev'] with n hn
    rw [nx_eq (p := ((Sn (ns n)).x ω, (Sn (ns n)).g ω)) hn.2.1 hn.2.2.1 hn.2.2.2.1]
    rfl
  · filter_upwards [h1, h2, hreg, hregn, h.cm] with ω c1 c2 c3 c4 c5 hpos
    obtain ⟨a1, a2, a3, a4, -⟩ := RS.next_pos (k := k) hU c3 hpos
    have hev : ∀ᶠ n in atTop, 0 < ((Sn (ns n)).next k δ ρ U q (θ' - θ)).κ ω :=
      c1.eventually (lt_mem_nhds hpos)
    have hev' := hev.mono fun n hn => RS.next_pos (k := k) hU (c4 (ns n)) hn
    obtain ⟨d1, d2⟩ := strand_conv (k := k) (wn := fun n => wd δ ρ ((Sn (ns n)).x ω))
      (an := fun n => (Sn (ns n)).st k δ ρ ω) a2 (hev'.mono fun n hn => hn.2.1) (c2 hpos).1
    have hm := (conf_unzip a2 a4.le).maps
    exact ⟨((c5 a1).1.tail hns.tendsto_atTop).comp_cv d1 hm,
      ((((c5 a1).2.tail hns.tendsto_atTop).comp_cv d1 hm).prod d2).comp (Φ := fun p : ℝ × ℝ => p.1 + p.2)
        (by fun_prop)⟩
  · filter_upwards [h1, h2, hreg, h.cm] with ω c1 c2 c3 c5 hpos
    obtain ⟨a1, a2, a3, a4, a5⟩ := RS.next_pos (k := k) hU c3 hpos
    exact ((c5 a1).1.tail hns.tendsto_atTop).at a5 (c2 hpos).2

end IGBlueprint.Lib.N40_1Fin
