import IGBlueprint.Lib.N53_1FinConFlo

/-!
# Node 53.1: an arm of a cell is the flow path of its side

`Smp.flow`: an arm which stays in the closed cell up to its merging time is a path `Flow` there. `Smp.band`: it stays there when the cell has a flow path of this
side at all: the arm cannot leave the compact set of the points of this path. `Smp.host`: so the arm is this path up to the merging time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N28_2Fin (Co neg LocArc Fol)
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N29_7Fin (LiftOK mem_clH)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)
open IGBlueprint.Lib.N36_2Fin (ang)

variable {p : Seed} {d : Walls} {l : Lens} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {F : WPField (sd p.q).r → PlaneRay} {w u : ℂ} {S : Set Sample}
  {g : PlaneField} {c : Side → ℝ → ℂ} {K : ℝ} {ι : Type} {q : ℕ → ℂ} {v : ι → Window × Window} {x : ℂ}

namespace Smp
variable (M : Smp p d l hk hG F w u S g c)
include M

/-- A real point of the side `s` lies on the wall of this side. -/
theorem on_wall {s : Side} {y : ℝ} (hy : y ∈ s.ray) : l.liftMap (y : ℝ) ∈ range (wlin p d s) := by
  obtain ⟨τ, -, -, h⟩ := wall_clk M.gd M.occ s
  exact ⟨_, (h y hy).symm⟩

/-- **The merging point.** -/
theorem last {e : Side} {Tm : ℝ} (hT0 : 0 < Tm) (hR : Runs (c e) (wlin p d e) Tm) (hTm : ∀ t > 0, Runs (c e) (wlin p d e) t → Tm ≤ t)
    (hb : ∀ r ∈ Icc 0 Tm, c e r ∈ Cl l) :
    ∃ (y₀ : ℝ) (T₀ : PlaneField) (R : Receiver) (A C : Passage) (s' t' : ℝ) (O : Window) (σ : ℝ → ℝ) (v₀ : ℝ), v₀ ∈ Ico 0 Tm ∧ y₀ ∈ e.ray ∧ bth l c e Tm = y₀ ∧
      Vis p.q (ang e) S (ufd p l g) (bth l c e) Tm v₀ Tm y₀ (U := ⊤) T₀ R A C s' t' O σ ∧ Mrg A C s' t' := by
  obtain ⟨τe, h1, h2⟩ := hR.co
  have hT : Tm ∈ Icc 0 Tm := ⟨hT0.le, le_rfl⟩
  rcases M.cases e (hb Tm hT) with ⟨-, h3⟩ | ⟨s, y, hy, h4, h5⟩
  · exact absurd ⟨τe, h1.symm⟩ (M.dom_off h3 e)
  obtain ⟨T₀, R, A, C, s', t', O, σ, -, v₀, k1, ⟨k2, k3, τ, k4, k5⟩ | ⟨v₁, k2, D, k3, k4, -, -, k5⟩⟩ :=
    M.ctc hT0 hy h5 hT0 (show Tm < Tm + 1 by linarith) hb fun τ _ => M.no_back hTm le_rfl s
  · by_cases he : e = s
    · subst he; exact ⟨y, T₀, R, A, C, s', t', O, σ, v₀, k1, hy, h4, k2, k3⟩
    · exact absurd k5 (M.no_co he hT0 k4)
  exfalso
  by_cases he : e = s
  · subst he; exact k5 τe h1 h2
  -- the arm would run along the other wall
  have hβ : ContinuousOn (bth l c e) (Icc Tm v₁) := bk_cont M.lok M.val (M.cont e).continuousOn k4
  obtain ⟨ε, hε, hi⟩ := M.inj_near e hT0
  have h6 : ∀ᶠ r in 𝓝[Icc Tm v₁] Tm, (bth l c e r).re ∈ s.ray := by
    have h7 : Tendsto (fun r => (bth l c e r).re) (𝓝[Icc Tm v₁] Tm) (𝓝 y) := by
      have := (Complex.continuous_re.tendsto _).comp (hβ Tm ⟨le_rfl, k2.1.le⟩)
      rwa [h4, Complex.ofReal_re] at this
    exact h7 ((ray_open s).mem_nhds hy)
  obtain ⟨m, hm, h7⟩ := Metric.mem_nhdsWithin_iff.1 h6
  set b := min v₁ (Tm + min ε m / 2) with hbd
  have hmm : 0 < min ε m := lt_min hε hm
  have b1 : Tm < b := lt_min k2.1 (by linarith)
  have b2 : b ≤ v₁ := min_le_left _ _
  have b3 : b ≤ Tm + min ε m / 2 := min_le_right _ _
  have b4 : min ε m ≤ ε := min_le_left _ _
  have b5 : min ε m ≤ m := min_le_right _ _
  have hmem : ∀ r ∈ Icc Tm b, c e r ∈ range (wlin p d s) := fun r hr => by
    have hr' : r ∈ Icc Tm v₁ := ⟨hr.1, hr.2.trans b2⟩
    have h8 : (bth l c e r).re ∈ s.ray := h7 ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2], hr'⟩
    rcases M.cases e (k4 r hr') with ⟨-, h9⟩ | ⟨s'', y', -, h9, h10⟩
    · obtain ⟨σ, -, -, h11⟩ := hR
      exact absurd ⟨_, (h11 r hr.1).symm⟩ (M.dom_off h9 e)
    · rw [h9, Complex.ofReal_re] at h8
      rw [h10]; exact M.on_wall h8
  obtain ⟨Q, hQ, hQ'⟩ := line_clk (M.line s)
  have hval : ∀ r ∈ Icc Tm b, wlin p d s (Q (c e r)) = c e r := fun r hr => by
    obtain ⟨τ, hτ⟩ := hmem r hr
    rw [← hτ, hQ']
  have hQc : ContinuousOn (Q ∘ c e) (Icc Tm b) := hQ.comp (M.cont e).continuousOn hmem
  have hQi : InjOn (Q ∘ c e) (Icc Tm b) := fun r hr r' hr' h => by
    refine hi (Icc Tm b) (Icc_subset_Icc (by linarith) (by linarith)) (fun r hr => k4 r ⟨hr.1, hr.2.trans b2⟩) hr hr' (congrArg (bk l) ?_)
    rw [← hval r hr, ← hval r' hr']; exact congrArg _ h
  have h0 := (hval Tm ⟨le_rfl, b1.le⟩).symm
  obtain ⟨n1, n2⟩ := M.no_co' he hT0 h0
  rcases hQc.strictMonoOn_of_injOn_Icc' b1.le hQi with h8 | h8
  · exact n1 ⟨b, b1, Q ∘ c e, rfl, hQc, h8, hval⟩
  · refine n2 ⟨b, b1, fun r => -(Q (c e r)), rfl, hQc.neg, fun r hr r' hr' h => neg_lt_neg (h8 hr hr' h), fun r hr => ?_⟩
    show wlin p d s (- -(Q (c e r))) = _
    rw [neg_neg]; exact hval r hr

/-- **The arm up to its merging time is a flow path.** -/
theorem flow (hq : p.q = dual K) (hRg : Rigid (dual K) S) (hRd : ∀ y ∈ S, Reads (dual K) y.1 y.2.2) (Y : Rdc K p l g c q v x) (hx : bk l u = x)
    {e : Side} {Tm : ℝ} (hT0 : 0 < Tm) (hR : Runs (c e) (wlin p d e) Tm) (hTm : ∀ t > 0, Runs (c e) (wlin p d e) t → Tm ≤ t)
    (hb : ∀ r ∈ Icc 0 Tm, c e r ∈ Cl l) : Flow K S q v (ufd p l g) x e (bth l c e) Tm := by
  have hkK : flowing (dual K) := hq ▸ hk
  obtain ⟨y₀, T₀, R, A, C, s', t', O, σ, v₀, h1, h2, h3, h4, h5⟩ := M.last hT0 hR hTm hb
  rw [hq] at h4
  refine { M.flo hq hRg hRd Y hx hTm hT0 le_rfl hb with last := ?_, stopL := ?_, stopE := ?_ }
  · rw [h3]; exact ⟨Complex.ofReal_im _, h2⟩
  · exact h4.stopL hkK (bk_cont M.lok M.val (M.cont e).continuousOn hb) h5
  · exact ⟨univ, univ_mem, fun r₀ _ s ρ X g₁ f α C₀ t₁ ht₁ τ₀ _ τ2 => h4.stopE hkK hRg hRd h5 C₀ ht₁ τ2⟩

/-- **The arm stays in the closed cell**, when there is a flow path of its side. -/
theorem band (hq : p.q = dual K) (hRg : Rigid (dual K) S) (hRd : ∀ y ∈ S, Reads (dual K) y.1 y.2.2) (Y : Rdc K p l g c q v x) (hx : bk l u = x)
    {e : Side} (hP : Pers K q v (ufd p l g) e) (hL : LateGo K S (ufd p l g) e) (hn : ∃ i : Ix q v, q i.1.1 = x) {β₀ : ℝ → ℂ} {T' : ℝ}
    (hF : Flow K S q v (ufd p l g) x e β₀ T') {Tm : ℝ} (hTm : ∀ t > 0, Runs (c e) (wlin p d e) t → Tm ≤ t) : ∀ r ∈ Icc 0 Tm, c e r ∈ Cl l := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r₁, hr₁, hr₁'⟩ := hcon
  have hd0 : c e 0 ∈ points l.dom := by rw [M.zero e 0 le_rfl]; exact M.mem
  have hdo : IsOpen (points l.dom) := l.dom.isOpen
  have hTm0 : 0 < Tm := by
    rcases hr₁.1.eq_or_lt with h | h
    · rw [← h] at hr₁'; exact absurd (dom_cl M.lok hd0) hr₁'
    · exact h.trans_le hr₁.2
  set Z := {T | 0 < T ∧ T ≤ Tm ∧ ∀ r ∈ Icc 0 T, c e r ∈ Cl l} with hZ
  -- steps to the right
  have grow : ∀ T, 0 ≤ T → T < Tm → (∀ r ∈ Icc 0 T, c e r ∈ Cl l) → ∃ T₁ ∈ Z, T < T₁ := fun T h0 h1 h2 => by
    suffices ∃ v > T, ∀ r ∈ Icc T v, c e r ∈ Cl l by
      obtain ⟨v, hv, h3⟩ := this
      refine ⟨min v Tm, ⟨lt_min (h0.trans_lt hv) hTm0, min_le_right _ _, fun r hr => ?_⟩, lt_min hv h1⟩
      rcases le_total r T with h | h
      exacts [h2 r ⟨hr.1, h⟩, h3 r ⟨h, hr.2.trans (min_le_left _ _)⟩]
    by_cases hd : c e T ∈ points l.dom
    · obtain ⟨ε, hε, h3⟩ := Metric.isOpen_iff.1 (hdo.preimage (M.cont e)) T hd
      refine ⟨T + ε / 2, by linarith, fun r hr => dom_cl M.lok (h3 ?_)⟩
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]
    · have hT0 : 0 < T := h0.lt_of_ne fun h => hd (h ▸ hd0)
      obtain ⟨s, y, hy, -, h3⟩ := (M.cases e (h2 T ⟨h0, le_rfl⟩)).resolve_left fun h => hd h.2
      obtain ⟨T₀, R, A, C, s', t', O, σ, v₀, -, v₁, h4, D, -, h5, -⟩ := M.bounce hTm hT0 h1 hy h3 hT0 (show T < T + 1 by linarith) h2
      exact ⟨v₁, h4.1, h5⟩
  obtain ⟨T₁, hT₁, -⟩ := grow 0 le_rfl hTm0 fun r hr => by rw [le_antisymm hr.2 hr.1]; exact dom_cl M.lok hd0
  have hbd : BddAbove Z := ⟨Tm, fun T h => h.2.1⟩
  set T := sSup Z with hT
  have hT0 : 0 < T := hT₁.1.trans_le (le_csSup hbd hT₁)
  have hTle : T ≤ Tm := csSup_le ⟨_, hT₁⟩ fun T h => h.2.1
  -- the points of the flow path
  set W := β₀ '' Icc 0 T' with hW
  have hWs : W ⊆ closure H \ {0} := by
    rintro _ ⟨r, hr, rfl⟩
    rcases hr.2.lt_or_eq with h | rfl
    · rcases hF.mem r ⟨hr.1, h⟩ with h1 | ⟨h1, h2⟩
      · exact H_cl h1
      · exact ⟨mem_clH.2 h1.ge, fun h3 => h2 (by rw [show β₀ r = 0 from h3]; rfl)⟩
    · obtain ⟨h1, h2⟩ := hF.last
      exact ⟨mem_clH.2 h1.ge, fun h3 => by rw [show β₀ r = 0 from h3] at h2; simp at h2⟩
  have hWc : IsClosed (l.liftMap '' W) := ((isCompact_Icc.image_of_continuousOn hF.cont).image_of_continuousOn (M.lok.cont.mono hWs)).isClosed
  have hon : ∀ r ∈ Ioo 0 T, c e r ∈ l.liftMap '' W := fun r hr => by
    obtain ⟨T₂, h1, h2⟩ := exists_lt_of_lt_csSup ⟨_, hT₁⟩ hr.2
    have h3 : ∀ r' ∈ Icc 0 r, c e r' ∈ Cl l := fun r' hr' => h1.2.2 r' ⟨hr'.1, hr'.2.trans h2.le⟩
    obtain ⟨s, hs, κ, -, h5, h6⟩ := flo_in hP hL hn hF (M.flo hq hRg hRd Y hx hTm hr.1 (h2.le.trans h1.2.1) h3)
    refine ⟨β₀ s, ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩, ?_⟩
    rw [← h6.pos s ⟨hs.1.le, le_rfl⟩, h5]
    exact (bk_mem (h3 r ⟨hr.1.le, le_rfl⟩)).2
  have hTon : c e T ∈ l.liftMap '' W := by
    have h1 : closure (Ioo 0 T) ⊆ c e ⁻¹' (l.liftMap '' W) := closure_minimal hon (hWc.preimage (M.cont e))
    rw [closure_Ioo hT0.ne] at h1
    exact h1 ⟨hT0.le, le_rfl⟩
  have hall : ∀ r ∈ Icc 0 T, c e r ∈ Cl l := fun r hr => by
    rcases hr.1.eq_or_lt with h | h
    · rw [← h]; exact dom_cl M.lok hd0
    rcases hr.2.lt_or_eq with h' | rfl
    · exact image_mono hWs (hon r ⟨h, h'⟩)
    · exact image_mono hWs hTon
  rcases hTle.lt_or_eq with h | h
  · obtain ⟨T₂, h1, h2⟩ := grow T hT0.le h hall
    exact absurd (le_csSup hbd h1) (not_le.2 h2)
  · exact hr₁' (hall r₁ ⟨hr₁.1, h ▸ hr₁.2⟩)

/-- **The arm is the flow path of its side**, and from its end on it runs along its wall. -/
theorem host (hq : p.q = dual K) (hRg : Rigid (dual K) S) (hRd : ∀ y ∈ S, Reads (dual K) y.1 y.2.2) (Y : Rdc K p l g c q v x) (hx : bk l u = x)
    {e : Side} (hP : Pers K q v (ufd p l g) e) (hL : LateGo K S (ufd p l g) e) (hn : ∃ i : Ix q v, q i.1.1 = x) {β₀ : ℝ → ℂ} {T' : ℝ}
    (hF : Flow K S q v (ufd p l g) x e β₀ T') :
    ∃ Tm > 0, Runs (c e) (wlin p d e) Tm ∧ (∀ r ∈ Icc 0 Tm, c e r ∈ Cl l) ∧ (c e '' Icc 0 Tm = l.liftMap '' (β₀ '' Icc 0 T')) ∧ c e Tm = l.liftMap (β₀ T') := by
  obtain ⟨Tm, h1, h2, h3⟩ := M.merge e
  have hb := M.band hq hRg hRd Y hx hP hL hn hF h3
  obtain ⟨κ, k0, k1, k2⟩ := flow_uniq hP hL hn hF (M.flow hq hRg hRd Y hx h1 h2 h3 hb)
  have h4 : ∀ r ∈ Icc 0 Tm, l.liftMap (bth l c e r) = c e r := fun r hr => (bk_mem (hb r hr)).2
  have h5 := (fol_img k2 k0 (r := T') ⟨hF.pos.le, le_rfl⟩).1
  rw [k1] at h5
  refine ⟨Tm, h1, h2, hb, ?_, ?_⟩
  · rw [h5, image_image]; exact (image_congr h4).symm
  · rw [← k2.pos T' ⟨hF.pos.le, le_rfl⟩, k1]; exact (h4 Tm ⟨h1.le, le_rfl⟩).symm

end Smp
end IGBlueprint.Lib.N53_1Fin
