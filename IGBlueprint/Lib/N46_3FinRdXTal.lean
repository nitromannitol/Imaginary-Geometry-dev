import IGBlueprint.Lib.N46_3FinRdXPas
import IGBlueprint.Lib.N46_3FinPth

/-!
# Node 46.3, `ReadStep`: the tails of the arms

**`Fpt.tail`**: far to the right the past of a visit is the whole closed strip, so each arm runs in the end along one of the two walls.
`fpt_of`: these facts from 46.1 and the lens of the strip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin.RdX

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N46_3Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (mem_range_of_notMem)
open IGBlueprint.Lib.N53_1Fin (Tl line_closed late_right)
open IGBlueprint.Lib.N48_4Fin (Str)

/-- A path to the right on a proper line runs along the line. -/
theorem tl_of {f x : ℝ → ℂ} (hf : ProperLine f) {t₀ : ℝ} (hc : ContinuousOn x (Ici t₀)) (hi : InjOn x (Ici t₀)) (hm : ∀ t ≥ t₀, x t ∈ range f)
    (hr : Tendsto (Complex.re ∘ x) atTop atTop) : ∃ σ, Tl x f t₀ σ := by
  have h1 : ∀ t, ∃ y, t₀ ≤ t → f y = x t := fun t => by
    by_cases ht : t₀ ≤ t
    · obtain ⟨y, hy⟩ := hm t ht; exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose σ hσ using h1
  have he : IsClosedEmbedding f := .of_continuous_injective_isClosedMap hf.cont hf.inj (line_closed hf)
  have hσc : ContinuousOn σ (Ici t₀) := by
    rw [he.isEmbedding.continuousOn_iff]
    exact hc.congr fun t ht => hσ t ht
  have hσi : InjOn σ (Ici t₀) := fun s hs t ht e => hi hs ht (by rw [← hσ s hs, ← hσ t ht, e])
  have htop : Tendsto σ atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    obtain ⟨T, hT⟩ := (late_right hf N).exists
    filter_upwards [hr.eventually_ge_atTop (f T).re, eventually_ge_atTop t₀] with t h1 h2
    by_contra h3
    have h4 := hT (σ t) (not_le.1 h3).le
    rw [hσ t h2] at h4
    exact absurd h1 (not_le.2 h4)
  refine ⟨σ, hσc, ?_, htop, fun s hs => (hσ s hs).symm⟩
  have hg : ContinuousOn (fun s => σ (t₀ + s)) (Ici 0) := hσc.comp (by fun_prop) fun s hs => by have : (0:ℝ) ≤ s := hs; show t₀ ≤ t₀ + s; linarith
  have hgi : InjOn (fun s => σ (t₀ + s)) (Ici 0) := fun s hs t ht e => by
    have h1 : (0:ℝ) ≤ s := hs
    have h2 : (0:ℝ) ≤ t := ht
    have := hσi (show t₀ ≤ t₀ + s by linarith) (show t₀ ≤ t₀ + t by linarith) e
    linarith
  have hsub : ∀ {s : ℝ}, s ∈ Ici t₀ → s - t₀ ∈ Ici (0:ℝ) := fun {s} hs => by have h : t₀ ≤ s := hs; show (0:ℝ) ≤ s - t₀; linarith
  rcases mono_or hg hgi with h | h
  · intro s hs t ht hst
    have := h (hsub hs) (hsub ht) (by linarith)
    simpa using this
  · exfalso
    obtain ⟨t, h1, h2⟩ := ((htop.eventually_gt_atTop (σ t₀)).and (eventually_gt_atTop t₀)).exists
    have := h (mem_Ici.2 le_rfl) (hsub (le_of_lt h2)) (sub_pos.2 h2)
    simp only [add_zero, add_sub_cancel] at this
    exact lt_asymm h1 this

/-- The past of a visit in the strip between `A` and `B`. -/
structure Fpt (A B : Passage) (d : InwardLift) (t : ℝ) (u : ℂ) (a b : OffRay) (O : Set ℂ) : Prop where
  str : Str A B
  apart : range A.pos ∩ range B.pos = ∅
  pas : Pas a b O
  cl : closure O = d.L '' Iic t
  at_ : d.L t = u
  cs : ∀ r, d.L r ∈ Cs A B
  far : ∃ M : ℝ, ∀ w ∈ Cs A B, M < w.re → w ∈ closure O

variable {A B : Passage} {d : InwardLift} {t : ℝ} {u : ℂ} {a b : OffRay} {O : Set ℂ}

theorem Fpt.sub (P : Fpt A B d t u a b O) : closure O ⊆ Cs A B := by
  rw [P.cl]; rintro _ ⟨r, -, rfl⟩; exact P.cs r

/-- Far to the right the frontier of the past is on the walls. -/
theorem Fpt.wall (P : Fpt A B d t u a b O) : ∃ M : ℝ, (∀ w ∈ Cs A B, M < w.re → w ∈ closure O) ∧ ∀ w ∈ frontier O, M < w.re → w ∈ range A.pos ∨ w ∈ range B.pos := by
  obtain ⟨M, hM⟩ := P.far
  refine ⟨M, hM, fun w hw hr => ?_⟩
  obtain ⟨h1, h2⟩ := P.sub (frontier_subset_closure hw)
  by_contra hn
  obtain ⟨n1, n2⟩ := not_or.1 hn
  have h3 : w ∈ upSet A.pos := by by_contra h; exact n1 (mem_range_of_notMem P.str.la h h1)
  have h4 : w ∈ downSet B.pos := by by_contra h; exact n2 (mem_range_of_notMem P.str.lc h2 h)
  have hop : IsOpen (upSet A.pos ∩ downSet B.pos ∩ {w | M < w.re}) :=
    (P.str.la.sides.1.inter P.str.lc.sides.2.1).inter (isOpen_lt continuous_const Complex.continuous_re)
  have h5 : w ∈ interior (closure O) := by
    refine mem_interior.2 ⟨_, fun v hv => hM v ⟨?_, ?_⟩ hv.2, hop, ⟨h3, h4⟩, hr⟩
    · exact fun h => disjoint_left.1 P.str.la.sides'.2.2.1 hv.1.1 h
    · exact fun h => disjoint_left.1 P.str.lc.sides'.2.2.1 h hv.1.2
  have h6 := P.pas.reg h5
  rw [P.pas.opn.frontier_eq] at hw
  exact hw.2 h6

theorem tail_of (P : Fpt A B d t u a b O) {x : ℝ → ℂ} (hc : Continuous x) (hi : InjOn x (Ici 0)) (hr : Tendsto (Complex.re ∘ x) atTop atTop)
    (hf : ∀ s ≥ 0, x s ∈ frontier O) : ∃ t₀ > 0, ∃ σ, Tl x A.pos t₀ σ ∨ Tl x B.pos t₀ σ := by
  obtain ⟨M, -, hM⟩ := P.wall
  obtain ⟨t₀, h1⟩ := ((hr.eventually_gt_atTop M).and (eventually_gt_atTop 0)).exists_forall_of_atTop
  have h0 : 0 < t₀ := (h1 t₀ le_rfl).2
  have h2 : ∀ s ≥ t₀, x s ∈ range A.pos ∨ x s ∈ range B.pos := fun s hs => hM _ (hf s (h0.le.trans hs)) (h1 s hs).1
  have ca := (line_closed P.str.la).isClosed_range
  have cb := (line_closed P.str.lc).isClosed_range
  have hp : IsPreconnected (x '' Ici t₀) := isPreconnected_Ici.image x hc.continuousOn
  have hii : InjOn x (Ici t₀) := hi.mono (Ici_subset_Ici.2 h0.le)
  have h3 : x '' Ici t₀ ⊆ range A.pos ∨ x '' Ici t₀ ⊆ range B.pos :=
    isPreconnected_iff_subset_of_disjoint_closed.1 hp _ _ ca cb (by rintro _ ⟨s, hs, rfl⟩; exact h2 s hs) (by rw [P.apart, inter_empty])
  rcases h3 with h3 | h3
  · obtain ⟨σ, hσ⟩ := tl_of P.str.la hc.continuousOn hii (fun s hs => h3 ⟨s, hs, rfl⟩) hr
    exact ⟨t₀, h0, σ, .inl hσ⟩
  · obtain ⟨σ, hσ⟩ := tl_of P.str.lc hc.continuousOn hii (fun s hs => h3 ⟨s, hs, rfl⟩) hr
    exact ⟨t₀, h0, σ, .inr hσ⟩

/-- **The past of a visit**, from 46.1. -/
theorem fpt_of {K : ℝ} {p : Seed} {z : ℕ → ℂ} {g : WPField p.r} {l : Lens} (S : Stp K p z g.rep l) (hv : stripAtVisit K p u g.rep)
    (a1 : Ari (regularArms p g.rep u).1 u) (a2 : Ari (regularArms p g.rep u).2 u)
    (la : ∀ t > 0, Lnj (regularArms p g.rep u).1.u t) (lb : ∀ t > 0, Lnj (regularArms p g.rep u).2.u t) :
    ∃ t O, Fpt (wallLines p (sectorWalls p g.rep)).1 (wallLines p (sectorWalls p g.rep)).2 (strp K p g) t u (regularArms p g.rep u).1 (regularArms p g.rep u).2 O ∧
      expPacked '' (stripPrefix K p u g.rep).trace = Pst (strp K p g) t := by
  obtain ⟨-, h2, -, -, -, -, ⟨G, hG, hB, hF⟩, hL⟩ := hv
  obtain ⟨θ, hR, hLe, E⟩ := S.run
  set c := highStrip K p g.rep with hc
  have hin : packed u ∈ c.trace := by
    by_contra hn
    exact connectedComponentIn_subset _ _ hL.2.1 (zero_not E hn)
  obtain ⟨t, e1, e2, e3⟩ := thr_c E hin
  have V : Lft (wallLines p (sectorWalls p g.rep)).1 (wallLines p (sectorWalls p g.rep)).2 l (chd K (l.field p 0 g.rep)) (lin c) θ := ⟨S.ful, hR, hLe⟩
  have hB' : c.run '' Icc 0 (kc t) = closure G := e2.symm.trans hB
  have hpole : pole ∉ closure G := by
    rw [← hB']
    rintro ⟨s, hs, e⟩
    obtain ⟨w, -, hw⟩ := run_mem E (t := s) ⟨hs.1, hs.2.trans (kc_mem t).2.le⟩
    exact OnePoint.coe_ne_infty w (hw.trans e)
  have P := pas_of hG hpole a1 a2 la lb hF
  have hE := emb_packed
  have hcl : closure {w | packed w ∈ G} = (lin c).L '' Iic t := by
    have h3 : closure {w | packed w ∈ G} = {w | packed w ∈ closure G} := (hE.isOpenMap.preimage_closure_eq_closure_preimage hE.continuous G).symm
    rw [h3, ← hB']
    ext w
    constructor
    · rintro ⟨s, hs, e⟩
      rcases hs.1.eq_or_lt with rfl | h0
      · exact absurd (e.symm.trans E.start) (packed_ne w)
      · obtain ⟨r, rfl⟩ := kc_surj ⟨h0, hs.2.trans_lt (kc_mem t).2⟩
        rw [run_kc E] at e
        exact ⟨r, kc_mono.le_iff_le.1 hs.2, packed_injective e⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨kc r, ⟨(kc_mem r).1.le, kc_mono.monotone hr⟩, run_kc E r⟩
  refine ⟨t, _, ⟨S.ful.str, S.ful.apart, P, hcl, e1, V.mem, ?_⟩, e3⟩
  obtain ⟨M, hM⟩ := V.right_bd t
  refine ⟨M, fun w hw hr => ?_⟩
  obtain ⟨r, rfl⟩ := V.hits hw
  rw [hcl]
  refine ⟨r, ?_, rfl⟩
  by_contra hn
  exact absurd (hM r (not_le.1 hn).le) (not_le.2 hr)

end IGBlueprint.Lib.N46_3Fin.RdX
