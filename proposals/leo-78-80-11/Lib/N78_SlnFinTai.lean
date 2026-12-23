import IGBlueprint.Lib.N78_SlnFinOrd

/-!
# Node 78.1, `OuterSuffix`: the tail after the access

`tail_curve`: the tail of a curve and of its packed lift after the same point. `Sig`: the time `σ` of `Fam.exists_sigma`.
`Sig.trace`: the tail of `b` is the closure of the chords of the lenses which are not enclosed.
`Sig.access`: `σ` is the last time of the path inside the filled stub.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology

namespace IGBlueprint.Lib.N78_SlnFin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk)
open IGBlueprint.Lib.N77_5Second (Triple Span pl gap)
open IGBlueprint.Lib.N77_5FinFst.Len (ex ex_mid ex_zero ex_one inner Clk)

local notation "I" => unitInterval

theorem par_cont {X : Curve} {r : ℝ → Sph} {φ : ℝ → ℝ} (P : N29_5Fin.Par X r φ) : ContinuousOn φ I := by
  let g : I → I := fun t => ⟨φ t, P.mem t t.2⟩
  have hg : StrictMono g := fun s t hst => P.mono s.2 t.2 hst
  have hs : Function.Surjective g := fun u => by
    obtain ⟨t, ht, e⟩ := P.surj u u.2
    exact ⟨⟨t, ht⟩, Subtype.ext e⟩
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp (hg.orderIsoOfSurjective g hs).continuous)

/-- A monotone change of time carries tails to tails. -/
theorem tail_eq {F G : ℝ → Sph} {φ : ℝ → ℝ} (hm : StrictMonoOn φ I) (hc : ContinuousOn φ I) (h1 : φ 1 = 1)
    (hG : ContinuousOn G I) (hI : MapsTo φ I I) (e : ∀ x ∈ I, F x = G (φ x)) {σ : ℝ} (hσ : σ ∈ I) :
    (Curve.ofFun fun x => F (σ + (1 - σ) * x)) = Curve.ofFun fun x => G (φ σ + (1 - φ σ) * x) := by
  have hJ : ∀ x ∈ Icc 0 (1 - σ), σ + x ∈ I := fun x hx => ⟨by linarith [hσ.1, hx.1], by linarith [hx.2]⟩
  refine N11_1FinFin.upTo_clock (F := fun x => F (σ + x)) (G := fun x => G (φ σ + x))
    (φ := fun x => φ (σ + x) - φ σ) (sub_nonneg.2 hσ.2) (by simp) (by simp [h1]) ?_ ?_ ?_ fun x hx => ?_
  · intro x hx y hy hxy
    exact sub_le_sub_right (hm.monotoneOn (hJ x hx) (hJ y hy) (by linarith)) _
  · exact (hc.comp (by fun_prop) hJ).sub continuousOn_const
  · refine hG.comp (by fun_prop) fun x hx => ?_
    exact ⟨by linarith [(hI hσ).1, hx.1], by linarith [hx.2]⟩
  · simp only [add_sub_cancel]
    exact e _ (hJ x hx)

theorem tail_curve {X : Curve} {b : Passage} {φ ψ ω : ℝ → ℝ} (hc : Clk X b φ ψ)
    (P : N29_5Fin.Par b.packedLine (fun t => pt (lineArc b.pos t)) ω) {σ : ℝ} (hσ : σ ∈ I) :
    X.part (φ σ) 1 = (b.packedLine.part (ω σ) 1).map expPacked := by
  have hω := P.mem σ hσ
  have hJ : ∀ x ∈ Icc (0 : ℝ) 1, ω σ + (1 - ω σ) * x ∈ I := fun x hx => by
    constructor <;> nlinarith [hω.1, hω.2, hx.1, hx.2]
  have hrun : ContinuousOn b.packedLine.run I := (N17_2Window.continuous_run _).continuousOn
  have hP : MapsTo b.packedLine.run I N53_2Fin.Pts := fun x hx => by
    obtain ⟨t, ht, rfl⟩ := P.surj x hx
    rw [P.run t ht]; exact arc_Pts b ht
  have hexp : ContinuousOn (fun x => expPacked (b.packedLine.run x)) I := N53_2Fin.exp_cont.comp hrun hP
  have h1 := tail_eq (F := ex b) (G := X.run) hc.mono hc.cφ hc.one (N17_2Window.continuous_run X).continuousOn
    hc.mφ (fun x hx => (hc.run x hx).symm) hσ
  have h2 := tail_eq (F := ex b) (G := fun x => expPacked (b.packedLine.run x)) P.mono (par_cont P) P.one hexp
    P.mem (fun x hx => by show _ = expPacked _; rw [P.run x hx]) hσ
  rw [Curve.part, Curve.part, N62_7Fin.map_ofFun (F := fun x => b.packedLine.run (ω σ + (1 - ω σ) * x)) (hrun.comp (by fun_prop) hJ)
    (hexp.comp (by fun_prop) hJ), ← h1, h2]

/-- What `σ` does. -/
structure Sig (S : Curve) (b : Passage) (K : Set ℕ) (L : ℕ → Lens) (σ : ℝ) : Prop where
  s0 : 0 ≤ σ
  s1 : σ < 1
  inn : ∀ m ∈ K, Fc S m → ∀ s t, Span (L m) b s t → t ≤ σ
  out : ∀ m ∈ K, ¬ Fc S m → ∀ s t, Span (L m) b s t → σ ≤ s
  near : ∀ ε < σ, ε < 0 ∨ ∃ m ∈ K, Fc S m ∧ ∃ s t, Span (L m) b s t ∧ ε < t

namespace Sig

variable {A S : Curve} {a b : Passage} {τ σ : ℝ} {K : Set ℕ} {L : ℕ → Lens} (G : Sig S b K L σ) (F : Fam a b K L)
  (h : Cfg A a b S τ)
include G F h

/-- After `σ` there are times in lenses which are not enclosed, near each time. -/
theorem dense {x : ℝ} (hx : x ∈ Icc σ 1) : x ∈ closure {y | y ∈ Icc σ 1 ∧ y ∈ I ∧ ∃ m ∈ K, ¬ Fc S m ∧
    ex b y ∈ phys (L m) ∧ ∀ s t, Span (L m) b s t → y ∈ Ioo s t} := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨y, hy, hyI, m, hm, hp, hs⟩ := F.dense h (u := max σ (x - ε)) (v := min 1 (x + ε)) (le_max_of_le_left G.s0)
    (max_lt (lt_min G.s1 (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith))) (min_le_left _ _)
  have h1 := (le_max_left σ (x - ε)).trans_lt hy.1
  have h2 := (le_max_right σ (x - ε)).trans_lt hy.1
  have h3 := hy.2.trans_le (min_le_right 1 (x + ε))
  refine ⟨y, ⟨⟨h1.le, hyI.2.le⟩, Ioo_subset_Icc_self hyI, m, hm, fun hf => ?_, hp, hs⟩, ?_⟩
  · obtain ⟨s, t, hst⟩ := F.span h hm
    linarith [G.inn m hm hf s t hst, (hs s t hst).2]
  · rw [Real.dist_eq, abs_lt]; constructor <;> linarith

theorem outside {x : ℝ} (hx : x ∈ Icc σ 1) : ex b x ∈ closedExterior S := by
  have hc : ContinuousWithinAt (ex b) I x := N77_2Fin.exp_arc_cont (pl h.tri.hb) x ⟨G.s0.trans hx.1, hx.2⟩
  have h1 := (hc.mono (fun y hy => hy.2.1)).mem_closure_image (G.dense F h hx)
  refine closure_mono ?_ h1
  rintro _ ⟨y, ⟨-, -, m, hm, hn, hp, -⟩, rfl⟩
  exact F.outer h hm hn hp

theorem trace : (fun x => pt (lineArc b.pos x)) '' Icc σ 1 =
    closure (⋃ m ∈ K \ {m | Fc S m}, (b.packedLine.between (L m).entry (L m).exit).trace) := by
  have hc := N77_2Fin.arc_cont (pl h.tri.hb)
  have hsub : Icc σ 1 ⊆ I := Icc_subset_Icc G.s0 le_rfl
  refine subset_antisymm ?_ (closure_minimal ?_ (isCompact_Icc.image_of_continuousOn (hc.mono hsub)).isClosed)
  · rintro _ ⟨x, hx, rfl⟩
    have h1 := ((hc x (hsub hx)).mono (fun y hy => hy.2.1)).mem_closure_image (G.dense F h hx)
    refine closure_mono ?_ h1
    rintro _ ⟨y, ⟨-, -, m, hm, hn, -, hs⟩, rfl⟩
    obtain ⟨s, t, hst⟩ := F.span h hm
    refine mem_iUnion₂.2 ⟨m, ⟨hm, hn⟩, ?_⟩
    rw [(N77_5Second.between_span h.tri.hb hst).1]
    exact ⟨_, ⟨y, Ioo_subset_Icc_self (hs s t hst), rfl⟩, rfl⟩
  · refine iUnion₂_subset fun m hm => ?_
    obtain ⟨s, t, hst⟩ := F.span h hm.1
    rw [(N77_5Second.between_span h.tri.hb hst).1, image_image]
    exact image_mono (Icc_subset_Icc (G.out m hm.1 hm.2 s t hst) hst.t1.2)

/-- `σ` is the last time inside the filled stub. -/
theorem access {B : Curve} {φ ψ : ℝ → ℝ} (hc : Clk B b φ ψ) :
    sSup {t | t ∈ I ∧ B.run t ∈ interior (connectedComponentIn S.traceᶜ pole)ᶜ} = φ σ := by
  have hσ : σ ∈ I := ⟨G.s0, G.s1.le⟩
  have hin : ∀ {y : Sph}, y ∈ interior (connectedComponentIn S.traceᶜ pole)ᶜ ↔ y ∉ closedExterior S := by
    intro y; rw [interior_compl]; rfl
  have hub : ∀ t ∈ {t | t ∈ I ∧ B.run t ∈ interior (connectedComponentIn S.traceᶜ pole)ᶜ}, t ≤ φ σ := by
    rintro t ⟨ht, h1⟩
    by_contra hn
    refine hin.1 h1 ?_
    have h2 := hc.mψ ht
    have h3 : σ < ψ t := by
      rw [← hc.mono.lt_iff_lt hσ h2, hc.φψ t ht]; exact not_le.1 hn
    have := G.outside F h (x := ψ t) ⟨h3.le, h2.2⟩
    rwa [← hc.run _ h2, hc.φψ t ht] at this
  refine le_antisymm (Real.sSup_le hub (hc.mφ hσ).1) (le_of_forall_lt fun u hu => ?_)
  by_cases hu0 : u < 0
  · exact hu0.trans_le (Real.sSup_nonneg fun t ht => ht.1.1)
  have huI : u ∈ I := ⟨not_lt.1 hu0, hu.le.trans (hc.mφ hσ).2⟩
  have hv : ψ u < σ := by rw [← hc.mono.lt_iff_lt (hc.mψ huI) hσ, hc.φψ u huI]; exact hu
  rcases G.near _ hv with h1 | ⟨m, hm, hf, s, t, hst, h1⟩
  · exact absurd (hc.mψ huI).1 (not_le.2 h1)
  have hts := G.inn m hm hf s t hst
  obtain ⟨y, hy, hyI, j, hj, hp, hs⟩ := F.dense h (u := max s (ψ u)) (v := t) (le_max_of_le_left hst.s0.1)
    (max_lt hst.lt h1) hst.t1.2
  have hyI' := Ioo_subset_Icc_self hyI
  have hjf : Fc S j := by
    by_contra hn
    obtain ⟨s', t', hst'⟩ := F.span h hj
    linarith [G.out j hj hn s' t' hst', (hs s' t' hst').1, hy.2]
  have hlt : u < φ y := by
    rw [← hc.φψ u huI]
    exact hc.mono (hc.mψ huI) hyI' ((le_max_right _ _).trans_lt hy.1)
  refine hlt.trans_le (le_csSup ⟨φ σ, hub⟩ ⟨hc.mφ hyI', hin.2 ?_⟩)
  rw [hc.run y hyI']
  exact disjoint_left.1 (F.face_disj h hj hjf) hp

end Sig

end IGBlueprint.Lib.N78_SlnFin
