import IGBlueprint.Lib.N53_1FinConFlw
import IGBlueprint.Lib.N53_1FinSDefs

/-!
# Node 53.1: the arms of a label in its cell, from the flow paths of the cell

`Smp.dens`: before its merging time an arm comes into the open cell in each interval of time. `PastC.clk`, `InSide.clk`: the clauses on the past pass through a clock.
`Smp.arms`: the arms of a sample whose cell has the two flow paths of the label are as in `CellArms`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Co neg LocArc Fol)
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)
open IGBlueprint.Lib.N48_1Fin (pairG)

section clock
variable {A : Curve} {β b : Side → ℝ → ℂ} {T' T : Side → ℝ} {κ : Side → ℝ → ℝ}

theorem PastC.clk (P : PastC A β T') (h0 : ∀ e, κ e 0 = 0) (hT : ∀ e, κ e (T' e) = T e) (hT' : ∀ e, 0 < T' e) (hF : ∀ e, Fol (β e) (b e) 0 (T' e) (κ e)) : PastC A b T := by
  have hi : ∀ e, ∃ R : ℝ → ℝ, R 0 = 0 ∧ (∀ r ∈ Icc 0 (T' e), R (κ e r) = r) ∧ Fol (b e) (β e) 0 (T e) R := fun e => by
    have := fol_inv (hF e) (h0 e) (hT' e).le
    rwa [hT e] at this
  have h1 : ∀ e, b e (T e) = β e (T' e) := fun e => by rw [← hT e]; exact (hF e).pos _ ⟨(hT' e).le, le_rfl⟩
  refine ⟨fun e t ht => ?_, fun z hz h => ?_, fun e x hx => ?_⟩
  · obtain ⟨R, r0, r1, r2⟩ := hi e
    rw [← r2.pos t ht]
    refine P.sub e _ ⟨?_, ?_⟩
    · rw [← r0]; exact r2.mono.monotoneOn ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
    · rw [← r1 (T' e) ⟨(hT' e).le, le_rfl⟩, hT e]; exact r2.mono.monotoneOn ht ⟨ht.1.trans ht.2, le_rfl⟩ ht.2
  · obtain ⟨e, t, ht, rfl⟩ := P.rim z hz h
    refine ⟨e, κ e t, ⟨?_, ?_⟩, ((hF e).pos t ht).symm⟩
    · rw [← h0 e]; exact (hF e).mono.monotoneOn ⟨le_rfl, (hT' e).le⟩ ht ht.1
    · rw [← hT e]; exact (hF e).mono.monotoneOn ht ⟨(hT' e).le, le_rfl⟩ ht.2
  · rw [h1]; exact P.side e x hx

theorem InSide.clk (P : InSide A β T') (h0 : ∀ e, κ e 0 = 0) (hT : ∀ e, κ e (T' e) = T e) (hT' : ∀ e, 0 < T' e) (hF : ∀ e, Fol (β e) (b e) 0 (T' e) (κ e)) : InSide A b T := by
  intro e F δ χ hX hoff
  obtain ⟨R, r0, r1, r2⟩ := fol_inv (hF e) (h0 e) (hT' e).le
  have r3 := r1 (T' e) ⟨(hT' e).le, le_rfl⟩
  rw [hT e] at r2 r3
  have hT0 : 0 < T e := by rw [← h0 e, ← hT e]; exact (hF e).mono ⟨le_rfl, (hT' e).le⟩ ⟨(hT' e).le, le_rfl⟩ (hT' e)
  have h1 : ∀ {x : ℝ}, x ∈ Ioo (-δ) δ → χ x ∈ Ioo 0 (T e) ∧ F x = b e (χ x) := fun hx => hX.clk _ (abs_lt.2 hx)
  have h2 := P e F δ (R ∘ χ) ⟨hX.pos, hX.cont, hX.diff, hX.inj, hX.maps, fun x hx => by
    obtain ⟨h3, h4⟩ := hX.clk x hx
    have h5 := Ioo_subset_Icc_self h3
    refine ⟨⟨?_, ?_⟩, by rw [h4]; exact (r2.pos _ h5).symm⟩
    · rw [← r0]; exact r2.mono ⟨le_rfl, hT0.le⟩ h5 h3.1
    · rw [← r3]; exact r2.mono h5 ⟨hT0.le, le_rfl⟩ h3.2⟩ fun s t ht hz => hoff s (κ s t) ⟨?_, ?_⟩ (by rw [(hF s).pos t ht]; exact hz)
  · exact ⟨fun h => h2.1 fun a ha c hc hac => r2.mono (Ioo_subset_Icc_self (h1 ha).1) (Ioo_subset_Icc_self (h1 hc).1) (h ha hc hac),
      fun h => h2.2 fun a ha c hc hac => r2.mono (Ioo_subset_Icc_self (h1 hc).1) (Ioo_subset_Icc_self (h1 ha).1) (h ha hc hac)⟩
  · rw [← h0 s]; exact (hF s).mono.monotoneOn ⟨le_rfl, (hT' s).le⟩ ht ht.1
  · rw [← hT s]; exact (hF s).mono.monotoneOn ht ⟨(hT' s).le, le_rfl⟩ ht.2

end clock

variable {p : Seed} {d : Walls} {l : Lens} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {F : WPField (sd p.q).r → PlaneRay} {w u : ℂ} {S : Set Sample}
  {g : PlaneField} {c : Side → ℝ → ℂ} {K : ℝ} {ι : Type} {q : ℕ → ℂ} {v : ι → Window × Window} {x : ℂ}

namespace Smp
variable (M : Smp p d l hk hG F w u S g c)
include M

/-- **Before the merging time the arm comes into the open cell in each interval.** -/
theorem dens {e : Side} {Tm : ℝ} (hTm : ∀ t > 0, Runs (c e) (wlin p d e) t → Tm ≤ t) (hb : ∀ r ∈ Icc 0 Tm, c e r ∈ Cl l) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ Tm) :
    ∃ r ∈ Ioo s t, c e r ∈ points l.dom := by
  by_contra hcon
  push Not at hcon
  set m := (s + t) / 2 with hm
  have m1 : s < m := by rw [hm]; linarith
  have m2 : m < t := by rw [hm]; linarith
  have m0 : 0 < m := by linarith
  obtain ⟨s', y, hy, h4, h5⟩ := (M.cases e (hb m ⟨m0.le, by linarith⟩)).resolve_left fun h => hcon m ⟨m1, m2⟩ h.2
  have hβ : ContinuousOn (bth l c e) (Icc 0 Tm) := bk_cont M.lok M.val (M.cont e).continuousOn hb
  obtain ⟨ε, hε, hi⟩ := M.inj_near e m0
  have h6 : ∀ᶠ r in 𝓝[Icc 0 Tm] m, (bth l c e r).re ∈ s'.ray := by
    have h7 : Tendsto (fun r => (bth l c e r).re) (𝓝[Icc 0 Tm] m) (𝓝 y) := by
      have := (Complex.continuous_re.tendsto _).comp (hβ m ⟨m0.le, by linarith⟩)
      rwa [h4, Complex.ofReal_re] at this
    exact h7 ((ray_open s').mem_nhds hy)
  obtain ⟨n, hn, h7⟩ := Metric.mem_nhdsWithin_iff.1 h6
  set b := min ((m + t) / 2) (m + min ε n / 2) with hbd
  have hmm : 0 < min ε n := lt_min hε hn
  have b1 : m < b := lt_min (by linarith) (by linarith)
  have b2 : b ≤ (m + t) / 2 := min_le_left _ _
  have b3 : b ≤ m + min ε n / 2 := min_le_right _ _
  have b4 : min ε n ≤ ε := min_le_left _ _
  have b5 : min ε n ≤ n := min_le_right _ _
  have hI : ∀ r ∈ Icc m b, r ∈ Icc 0 Tm := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hmem : ∀ r ∈ Icc m b, c e r ∈ range (wlin p d s') := fun r hr => by
    have h8 : (bth l c e r).re ∈ s'.ray := h7 ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2], hI r hr⟩
    obtain ⟨s'', y', -, h9, h10⟩ := (M.cases e (hb r (hI r hr))).resolve_left fun h => hcon r ⟨by linarith [hr.1], by linarith [hr.2]⟩ h.2
    rw [h9, Complex.ofReal_re] at h8
    rw [h10]; exact M.on_wall h8
  obtain ⟨Q, hQ, hQ'⟩ := line_clk (M.line s')
  have hval : ∀ r ∈ Icc m b, wlin p d s' (Q (c e r)) = c e r := fun r hr => by
    obtain ⟨τ, hτ⟩ := hmem r hr
    rw [← hτ, hQ']
  have hQc : ContinuousOn (Q ∘ c e) (Icc m b) := hQ.comp (M.cont e).continuousOn hmem
  have hQi : InjOn (Q ∘ c e) (Icc m b) := fun r hr r' hr' h => by
    refine hi (Icc m b) (Icc_subset_Icc (by linarith) (by linarith)) (fun r hr => hb r (hI r hr)) hr hr' (congrArg (bk l) ?_)
    rw [← hval r hr, ← hval r' hr']; exact congrArg _ h
  have h0 := (hval m ⟨le_rfl, b1.le⟩).symm
  rcases hQc.strictMonoOn_of_injOn_Icc' b1.le hQi with h8 | h8
  · have h9 : Co (c e) (wlin p d s') m (Q (c e m)) := ⟨b, b1, Q ∘ c e, rfl, hQc, h8, hval⟩
    by_cases he : e = s'
    · subst he; linarith [hTm m m0 (M.stay m0 h9)]
    · exact M.no_co he m0 h0 h9
  · have h9 : Co (c e) (neg (wlin p d s')) m (-(Q (c e m))) := ⟨b, b1, fun r => -(Q (c e r)), rfl, hQc.neg, fun r hr r' hr' h => neg_lt_neg (h8 hr hr' h), fun r hr => by
      show wlin p d s' (- -(Q (c e r))) = _
      rw [neg_neg]; exact hval r hr⟩
    by_cases he : e = s'
    · subst he; exact ((M.arm e m m0).cr (M.wal e _) h0).norev (N29_12Fin.Co.exp (y := neg (wlin p d e)) h9)
    · exact (M.no_co' he m0 h0).2 h9

/-- **The arm is the flow path of its side**, with a clock. -/
theorem hostc (hq : p.q = dual K) (hRg : Rigid (dual K) S) (hRd : ∀ y ∈ S, Reads (dual K) y.1 y.2.2) (Y : Rdc K p l g c q v x) (hx : bk l u = x)
    {e : Side} (hP : Pers K q v (ufd p l g) e) (hL : LateGo K S (ufd p l g) e) (hn : ∃ i : Ix q v, q i.1.1 = x) {β₀ : ℝ → ℂ} {T' : ℝ}
    (hF : Flow K S q v (ufd p l g) x e β₀ T') :
    ∃ Tm > 0, Runs (c e) (wlin p d e) Tm ∧ (∀ t > 0, Runs (c e) (wlin p d e) t → Tm ≤ t) ∧ (∀ r ∈ Icc 0 Tm, c e r ∈ Cl l) ∧
      ∃ κ, κ 0 = 0 ∧ κ T' = Tm ∧ Fol β₀ (bth l c e) 0 T' κ := by
  obtain ⟨Tm, h1, h2, h3⟩ := M.merge e
  have hb := M.band hq hRg hRd Y hx hP hL hn hF h3
  exact ⟨Tm, h1, h2, h3, hb, flow_uniq hP hL hn hF (M.flow hq hRg hRd Y hx h1 h2 h3 hb)⟩

end Smp

/-- **The arms of a label in its cell.** -/
theorem Smp.arms {G : HGraph} (M : Smp p (sectorWalls p g) l hk hG F w u S g (armOf p g u)) (hq : p.q = dual K) (hRg : Rigid (dual K) S)
    (hRd : ∀ y ∈ S, Reads (dual K) y.1 y.2.2) (Y : Rdc K p l g (armOf p g u) q v x) (hx : bk l u = x) (hP : ∀ e, Pers K q v (ufd p l g) e)
    (hL : ∀ e, LateGo K S (ufd p l g) e) (hn : ∃ i : Ix q v, q i.1.1 = x) (hH : HostGoodS K G S q v x (ufd p l g))
    (hc : cel K G p g l = pairG K G (signedIn (dual K) (ufd p l g))) : ∃ T, CellArms K G p g l u T := by
  obtain ⟨β, T', hF, h1, h2⟩ := hH
  choose T t1 t2 t3 t4 κ k0 k1 k2 using fun e => M.hostc hq hRg hRd Y hx (hP e) (hL e) hn (hF e)
  have hpos : ∀ e, 0 < T' e := fun e => (hF e).pos
  have e1 : cellPast K G p g l u = (pairG K G (signedIn (dual K) (ufd p l g))).byLabel (value (exchange (pt x))) := by unfold cellPast; rw [hc, hx]
  refine ⟨T, t1, t4, fun e s t hs hst ht => M.dens (t3 e) (t4 e) hs hst ht, t2, ?_, ?_⟩
  · rw [e1]; exact h1.clk k0 k1 hpos k2
  · rw [e1]; exact h2.clk k0 k1 hpos k2

end IGBlueprint.Lib.N53_1Fin
