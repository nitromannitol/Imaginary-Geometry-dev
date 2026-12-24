import IGBlueprint.Lib.N78_MsmShr
import IGBlueprint.Lib.N78_MsmRec
import IGBlueprint.Lib.N79_1FedMrgCon
import IGBlueprint.Lib.N63_2FinRul

/-!
# Node 78.1, `success_merged`, `ArcStep`: gap zero and the common arc

`Con k b z d G`: the facts of the field (rays regular, with their flow line heights, and the local rule between a ray of the dense list and the ray from `z`).
`glue`: the bank is a shore along the line, and the end of the ray of the pocket is a record on the ray from `z`; if the index is the one of the gap zero (`0` on the right half
line, `1` on the left), then the line and the ray have a signed contact of height zero (`N63_2Fin.sideStep`), so by the rule a common outgoing arc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Msm

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N66_1Fin (Seat)
open IGBlueprint.Lib.N28_2Fin (IsPath Twin Fine Fol Co)
open IGBlueprint.Lib.N43_1Fin (half_fits half_greenian)
open IGBlueprint.Lib.N43_2Fin (version isProb_law)
open IGBlueprint.Lib.N79_1FedMrg (Turns linePass path_of ride_twin)
open IGBlueprint.Lib.N63_2Fin (Shore wallTurn recordGap)

variable {k : ℝ} {b : Steps} {z : ℂ} {d : ℕ → ℂ} {G : HField}

/-- What is used of the field. -/
structure Con (k : ℝ) (b : Steps) (z : ℂ) (d : ℕ → ℂ) (G : HField) : Prop where
  fine : ∀ w, (w = z ∨ w ∈ range d) → Fine (around hWin w) (halfRay k 0 b w G)
  seat : ∀ w, (w = z ∨ w ∈ range d) → ∀ s ∈ (rayPa k b w G).I, Seat k G (rayPa k b w G) s
  rule : ∀ j, ∀ s ∈ (rayPa k b (d j) G).I, ∀ t ∈ (rayPa k b z G).I, (rayPa k b (d j) G).pos s = (rayPa k b z G).pos t →
    ¬ (rayPa k b (d j) G).sameIn (rayPa k b z G) s t →
      ∃ (A C : Passage) (s' t' : ℝ), Twin (rayPa k b (d j) G) A s s' ∧ Twin (rayPa k b z G) C t t' ∧ A.rule C k s' t'

theorem ae_con (hk : flowing k) (hb : b.valid) (hz : z ∈ H) (hd : denseList hWin d) : ∀ᵐ G ∂b.law, Con k b z d G := by
  have hdH : ∀ i, d i ∈ H := fun i => hd.1 ⟨i, rfl⟩
  let w : Option ℕ → ℂ := fun i => i.elim z d
  have hw : ∀ i, w i ∈ H := fun i => by cases i <;> [exact hz; exact hdH _]
  have hlaw : (Background.proper hWin b.mean).law = b.law := ite_eq_right half_greenian.2.1
  have hS : SameField (.proper hWin b.mean) k b.law w (fun _ => 0) id fun h i => halfRay k 0 b (w i) h :=
    ⟨hk, half_fits hb, isProb_law hk hb, ⟨aemeasurable_id, by rw [hlaw]; exact Measure.map_id⟩, fun i => (version hk hb (hw i)).2⟩
  filter_upwards [N66_1Fin.ray_seat hS, N62_8Fin.pairStepE hk _ _ _ _ _ _ hS (fun _ => univ) fun _ _ => Eventually.of_forall fun _ => trivial] with G g1 g2
  have hsel : ∀ v, (v = z ∨ v ∈ range d) → ∃ i, w i = v := by
    rintro v (rfl | ⟨j, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some j, rfl⟩
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun j s hs t ht h1 h2 => ?_⟩
  · obtain ⟨i, rfl⟩ := hsel v hv; exact (g1 i).1
  · obtain ⟨i, rfl⟩ := hsel v hv; exact (g1 i).2
  · obtain ⟨-, -, g3⟩ := g2 (some j) none
    obtain ⟨A, C, s', t', O, -, -, T1, T2, -, hr, -⟩ := g3 s hs t ht h1 h2
    exact ⟨A, C, s', t', T1, T2, hr⟩

variable {f : SphereMap} {L : ℂ → ℂ → ℝ} {X : Curve} {S : ℝ → ℝ → ℝ} {y r : ℝ} {ω : ℝ → ℝ} {e : Side} {Y : Passage}

/-- The index of the gap zero on the side `e`. -/
def idx (e : Side) : ℤ := match e with | .left => 0 | .right => 1

/-- The turns between the lifts here and those of `N63_2Fin.SideStep`. -/
def sft (e : Side) : ℤ := match e with | .left => 1 | .right => -1

/-- **The contact has height zero.** -/
theorem signed_zero (hk : flowing k) {a : Passage} (hao : a.offset = 0) (hYo : Y.offset = 0) (hY : IsPath Y) (hL : PairLift (closure H) (localCoord f) L)
    (hS : Shore a e f L y (e.select 0 π) r ω) (hR : Rec f L Y y (idx e)) : ∃ v ∈ Y.I, a.signed Y k (ω 0) v e 0 := by
  obtain ⟨b, r₀, v, hr, -, bc, bs, b1, bH, bap, hv, hpt, hev⟩ := hR
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = sft e := ⟨_, rfl⟩
  have hft : fullTurn = 2 * π := rfl
  let bb : Passage := ⟨b.I, b.pos, fun s t => b.arg s t + m * fullTurn, 0⟩
  let L' : ℂ → ℂ → ℝ := fun z w => L z w + (-m : ℤ) * fullTurn
  let a' : Passage := ⟨a.I, a.pos, a.arg, -e.opp.θ * chi k⟩
  let Y' : Passage := ⟨Y.I, Y.pos, Y.arg, -e.opp.θ * chi k⟩
  have hL' : PairLift (closure H) (localCoord f) L' :=
    ⟨hL.1.add continuousOn_const, fun z hz w hw h => ⟨(N29_1.argOf_add_int_mul _).2 (hL.2 z hz w hw h).1, by
      show L z w + _ = L w z + _; rw [(hL.2 z hz w hw h).2]⟩⟩
  have hS' : Shore a' e f L' y (wallTurn e e) r ω := by
    refine ⟨hS.pos, hS.cont, hS.fin, hS.arc, hS.time, hS.mono, hS.mem, fun x hx x' hx' h => ?_⟩
    have h1 := hS.arg x hx x' hx' h
    show a.arg _ _ = L _ _ + (-m : ℤ) * fullTurn + wallTurn e e
    rw [h1, hm, hft]
    cases e <;> simp only [sft, wallTurn, Side.select] <;> push_cast <;> ring
  have hY' : IsPath Y' := ⟨hY.1, hY.2⟩
  have bs' : liftedSecants (Icc r₀ 1) bb.pos bb.arg :=
    ⟨bs.1.add continuousOn_const, fun p hp => (N29_1.argOf_add_int_mul _).2 (bs.2 p hp)⟩
  have hlate : ∀ᶠ u in 𝓝[<] (1:ℝ), u ∈ Ico r₀ 1 := mem_of_superset (Ioo_mem_nhdsLT hr) Ioo_subset_Ico_self
  have hrec : bb.directedRecord r₀ 1 y e := by
    refine ⟨hr, bc, N79_1FedMrg.inj_of bs, bs', b1, fun u hu => ?_, (hlate.mono fun u hu => bH u hu).frequently, fun u hu x hx => ?_⟩
    · rcases hu.2.eq_or_lt with h | h
      · show b.pos u ∈ _
        rw [h, b1, show closure H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]
        exact (Complex.ofReal_im y).ge
      · exact subset_closure (bH u ⟨hu.1, h⟩)
    · have h1 : 0 < (b.pos u).im := bH u hu
      rw [show b.pos u = x from hx, Complex.ofReal_im] at h1
      exact absurd h1 (lt_irrefl _)
  have hg : bb.groundedAt k r₀ 1 e 0 := by
    have h1 := bap r₀ ⟨le_rfl, hr⟩
    have h2 : bb.approach r₀ 1 = b.approach r₀ 1 + m * fullTurn := by
      show b.arg r₀ 1 + m * fullTurn - _ = b.arg r₀ 1 - _ + m * fullTurn
      ring
    show (0:ℝ) + chi k * bb.approach r₀ 1 = _
    rw [h2, h1, hm, hft]
    cases e <;> simp only [sft, idx, Side.select, period] <;> push_cast <;> ring
  have h1 := N63_2Fin.sideStep k hk a' Y' bb e e f L' y r₀ 1 v r ω hL' hS' hY' rfl rfl hrec hg hv hpt (hlate.mono fun u hu => by
    obtain ⟨p, hp, hpv, hpc, hrel⟩ := hev u hu
    refine ⟨p, hp, hpv, hpc, ?_⟩
    show (0:ℝ) + chi k * (b.arg u 1 + m * fullTurn + (L (b.pos u) (b.pos 1) + (-m : ℤ) * fullTurn)) = -e.opp.θ * chi k + e.opp.θ * chi k + chi k * Y.arg p v
    rw [← hrel]; push_cast; ring)
  have h2 : recordGap k e e = 0 := by
    cases e <;> simp only [recordGap, Side.select, Side.θ, Side.sign, period, reduceCtorEq, ite_true, ite_false] <;> ring
  rw [h2, mul_zero] at h1
  obtain ⟨g1, F, g2, g3, m', n', g4, g5⟩ := h1
  refine ⟨v, N63_2Fin.mem_time hv, g1, F, g2, g3, m', n', g4, ?_⟩
  rw [hao, hYo, g5]
  show -e.opp.θ * chi k - -e.opp.θ * chi k + _ = _
  ring

/-- **The common arc.** -/
theorem glue (hk : flowing k) (E : Con k b z d G) (hT : Turns k G X 0 S)
    (hRd : ∀ t ∈ Ioo (0:ℝ) 1, X.run t ∈ half → ∃ j τ, N62_6Fin.Ride (fun s => value (X.run s)) (N43_2Fin.Xr k 0 b (d j) G) (N43_2Fin.Lv k 0 b (d j) G) t τ)
    (hL : PairLift (closure H) (localCoord f) L) (hS : Shore (linePass X S) e f L y (e.select 0 π) r ω) (hω : ω 0 ∈ Ioo (0:ℝ) 1)
    (hX : X.run (ω 0) ∈ half) (hR : Rec f L (rayPa k b z G) y (idx e)) :
    ∃ s ∈ (rayPa k b z G).I, Co (rayPa k b z G).pos (fun s => value (X.run s)) s (ω 0) := by
  have hχ : 0 < chi k := N43_1Fin.chi_pos hk
  have oa : ∀ w', (rayPa k b w' G).offset = 0 := fun w' => by
    show -0 * (Seed.flow k 0 0).σ - ((0 : ℤ) : ℝ) * (Seed.flow k 0 0).r = 0; push_cast; ring
  set a := rayPa k b z G with ha
  have pa : IsPath a := N28_2Fin.Fine.isPath (p := .flow k 0 0) (θ := 0) (j := 0) (E.fine z (.inl rfl))
  obtain ⟨v, hv, hsg⟩ := signed_zero hk (a := linePass X S) rfl (oa z) pa hL hS hR
  set τ := ω 0
  have hXH : 0 < (value (X.run τ)).im := by
    obtain ⟨u, hu, hu'⟩ := hX
    rw [← hu']; exact hu
  obtain ⟨j, ρ, ε, hε, σ, hσ, hFol, hσL⟩ := hRd τ hω hX
  have hFj := E.fine (d j) (.inr ⟨j, rfl⟩)
  set c := rayPa k b (d j) G with hc
  have pc : IsPath c := N28_2Fin.Fine.isPath (p := .flow k 0 0) (θ := 0) (j := 0) hFj
  set x := linePass X S with hx
  have px : IsPath x := path_of (hT.cont.mono Ioo_subset_Ico_self) (N27_5.liftedSecants_mono Ioo_subset_Ico_self hT.secants)
  set δ := min ε (min (τ / 2) ((1 - τ) / 2)) with hδ
  have δ0 : 0 < δ := lt_min hε (lt_min (by linarith [hω.1]) (by linarith [hω.2]))
  have δ1 : δ ≤ ε := min_le_left _ _
  have δ2 : δ ≤ τ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have δ3 : δ ≤ (1 - τ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have i2 : Icc (τ - δ) (τ + δ) ⊆ Icc (τ - ε) (τ + ε) := Icc_subset_Icc (by linarith) (by linarith)
  have T2 : Twin x c τ (σ τ) := by
    refine ride_twin (u := τ - δ) (t := τ + δ) hχ px pc (oa (d j)).symm ⟨by linarith, by linarith⟩
      (fun s hs => ⟨by linarith [hs.1, hω.1], by linarith [hs.2, hω.2]⟩)
      ⟨hFol.cont.mono i2, hFol.mono.mono i2, fun s hs => ?_⟩ (fun s hs => (hσL s (i2 hs)).1) hXH (hT.banked τ hω hXH)
      (E.seat (d j) (.inr ⟨j, rfl⟩) _ (hσL τ (i2 ⟨by linarith, by linarith⟩)).1)
    have e1 : c.pos (σ s) = _ := hFj.pos_eq (hσL s (i2 hs)).1
    rw [e1]; exact hFol.pos s (i2 hs)
  have T1 : Twin a a v v := by
    obtain ⟨δ', h1, h2, -⟩ := pa.arc v hv
    have h3 : N28_2Fin.Push a a v v := ⟨rfl, δ', h1, id, rfl, h2, h2, continuousOn_id, strictMonoOn_id, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    exact ⟨h3, h3, pa, pa, hv, hv⟩
  have hs1 : c.signed a k (σ τ) v e 0 := N28_2Fin.signed_tr T2 T1 hsg
  obtain ⟨A, C, s', t', T3, T4, hrule⟩ := E.rule j (σ τ) T2.hb v hv hs1.1.2.2 (N63_2Fin.not_sameIn pc pa T2.hb hv hs1)
  have hs2 := N28_2Fin.signed_tr T3 T4 hs1
  have hout := ((hrule.2.1 e 0 hs2).2.2.2.1).1 (mul_zero _)
  have h3 := N28_2Fin.out_tr T2.symm T1 (N28_2Fin.out_tr T3.symm T4.symm hout)
  exact ⟨v, hv, ((N28_2Fin.sameOut_iff px pa hω hv).1 (N27_5Fin.sameOut_of_matchedOut h3)).symm⟩

end IGBlueprint.Lib.N78_Msm
