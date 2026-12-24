import IGBlueprint.Lib.N78_MhgCod
import IGBlueprint.Lib.N78_MhdMis
import IGBlueprint.Lib.N78_2Facts
import IGBlueprint.Lib.N8_1FinAct

/-!
# Node 78.1, the graph of the flow law: the clause `FlowPart` has codes

`fwd`: a law with `FlowPart` has codes with `Geo` and `Lws`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint.E3 (HeldPath FlowPart)
open IGBlueprint.Lib.N78_CcdFin (lk_ex)
open IGBlueprint.Lib.N79_1Rul (complete IsLast)
open IGBlueprint.Lib.N78_Mhd (exists_seat last_of)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext ext_cont ext_eq)

namespace IGBlueprint.Lib.N78_Mhg

attribute [-instance] IGBlueprint.curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

variable {p : PairParameters} {I : AnnularCut} {A B : Curve} {s : Bool} {D D' : Chamber} {ν : Measure Curve}

theorem comp_same {R U V : Set Sph} (hU : IsComp R U) (hV : IsComp R V) {x : Sph} (h : x ∈ U) (h' : x ∈ V) : U = V := by
  obtain ⟨z, hz, rfl⟩ := hU
  obtain ⟨w, hw, rfl⟩ := hV
  rw [connectedComponentIn_eq h, connectedComponentIn_eq h']

/-- A chamber is complete when its exit is not on the outer edge. -/
theorem off_iff (hI : I.marked) (o : I.ordered (if s then (A, B) else (B, A))) (hD : D ∈ I.disks A s) :
    Disjoint (closure D.U) I.oneEdge ↔ D.leave ∉ I.oneEdge := by
  constructor
  · exact fun h h' => disjoint_left.1 h (N79_1Rul.Nea.ends_closure hD.2.1).2 h'
  · intro h
    by_contra hn
    obtain ⟨-, -, -, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := exists_seat hI o
    exact h (last_of S.stage hD (not_disjoint_iff_nonempty_inter.1 hn)).2

/-- The code of a chamber, with the places of the base points. -/
theorem code_dom (hI : I.marked) (o : I.ordered (if s then (A, B) else (B, A))) (hD : D ∈ I.disks A s) : ∃ (f : Maps) (y : Side → ℝ),
    ch f = D ∧ EqOn (ext f) D.chart (closure half) ∧ Cht I A s f ∧ Pts I A s (f o0) (ext f) y ∧ Fre f ∧ I.word p s A D = wd p s I (f o0) y := by
  obtain ⟨f, h1, h2, h3⟩ := cht_ex hD
  have h0 : f o0 = D.enter := congrArg Chamber.enter h1
  have hy : ∃ y : Side → ℝ, Pts I A s (f o0) (ext f) y := by
    by_cases h : s = false ∧ f o0 = I.start false
    · choose x hx using base_in hI o h.1 hD (h0 ▸ h.2)
      exact ⟨x, fun _ _ σ => (h2 (N9_8.realPt_mem_closure_half _)).trans (hx σ)⟩
    · exact ⟨fun _ => 0, fun a b => absurd ⟨a, b⟩ h⟩
  obtain ⟨y, hy⟩ := hy
  refine ⟨f, y, h1, h2, h3, hy, fun q => dist_pos.2 fun e => far_pole hI o hD ?_, ?_⟩
  · rw [← e, ← ext_eq f q.2, h2 q.2]
    exact N79_1Rul.chart_image hD.2.1 ⟨q.1, q.2, rfl⟩
  · have h4 : EqOn (ext f) (D.chart ∘ dilation 1) (closure half) := fun q hq => by
      show _ = D.chart (dilation 1 q)
      rw [N8_1Fin.dilation_one]; exact h2 hq
    rw [word_of (p := p) hD.2.1 one_pos h4 (h0 ▸ hy), wd_dil, h0]
    simp only [one_mul]

theorem flw_congr {q : ℝ} {F : SphereMap} {w : Word} {G G' : Curve → HField} (h : Flw q ν F w G) (he : ∀ᵐ B ∂ν, G' B = G B) : Flw q ν F w G' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ⟨h2.1.congr (he.mono fun _ h => h.symm), (Measure.map_congr he).trans h2.2⟩, ?_⟩
  filter_upwards [h3, he] with B a b
  rw [b]; exact a

theorem fwd (hp : p.good) (hI : I.marked) (o : HeldPath I A s) [IsProbabilityMeasure ν] (h : FlowPart I p A s ν) :
    ∃ c : Bc × (Lc × (ℕ → Kc)), Geo p s I A c.1 c.2.1 c.2.2 ∧ Lws p s I A ν c.2.1 c.2.2 := by
  classical
  have hh := o
  obtain ⟨A', o⟩ := o
  have hq : 0 < p.q := hp.1.1
  obtain ⟨⟨G, hG, hind⟩, ⟨D₀, hD₀, hne, w, hw, hgiv⟩, hpri, hord⟩ := h
  change ∀ D ∈ complete I A s, _ at hG
  change iIndepFun (fun D : complete I A s => fun B => (D.val.piece B, G D.val B)) ν at hind
  change ∀ᵐ B ∂ν, ∀ D ∈ complete I A s, ∀ C ∈ complete I A s, D ≠ C → D.prior C B ∨ C.prior D B at hpri
  obtain ⟨hsep, -, -, f', g', e', e'', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := exists_seat hI o
  have hlast : IsLast I A s D₀ := last_of S.stage hD₀ hne
  -- the held line
  obtain ⟨β, hβ⟩ : ∃ β, N78_CcdFin.Lk β A := by
    have hnp := Root782.ordered_no_pole _ _ o
    cases s
    · exact lk_ex (o.1 true).1 hnp.2
    · exact lk_ex (o.1 false).1 hnp.1
  obtain ⟨E, hE⟩ := rdg_ex hI
  -- the complete chambers
  have hK : ∀ D : complete I A s, ∃ k : Kc, k.1.1 = true ∧ ch k.1.2 = D.1 ∧ (Cht I A s k.1.2 ∧ k.1.2 o1 ∉ I.oneEdge) ∧ Pts I A s (k.1.2 o0) (ext k.1.2) k.2.1 ∧
      Flw p.q ν (ext k.1.2) (wd p s I (k.1.2 o0) k.2.1) (fun B => uni (k.2.2, B)) ∧ ∀ᵐ B ∂ν, uni (k.2.2, B) = G D.1 B := by
    rintro ⟨D, hD⟩
    obtain ⟨f, y, h1, h2, h3, h4, -, h5⟩ := code_dom (p := p) hI o hD.1
    have h6 := hG D hD
    obtain ⟨c, hc⟩ := exists_uni.choose_spec.2 ν (G D) h6.2.1.1
    have h7 : Flw p.q ν (ext f) (I.word p s A D) (G D) := code_of hq hD.1.2.1 h2 h6 (hord.mono fun B hB =>
      Piece.pocket_inside I hI hsep A B s hB D hD.1 hD.2)
    rw [h5] at h7
    have h8 : f o1 = D.leave := congrArg Chamber.leave h1
    exact ⟨((true, f), (y, c)), rfl, h1, ⟨h3, by rw [h8]; exact (off_iff hI o hD.1).1 hD.2⟩, h4, flw_congr h7 hc, hc⟩
  choose K k1 k2 k3 k4 k5 k6 using hK
  have hcnt : Countable (complete I A s) := (N78_Mhd.countable_disks hI o).to_subtype
  obtain ⟨e, he⟩ := exists_injective_nat (complete I A s)
  let k : ℕ → Kc := fun n => if h : ∃ D, e D = n then K h.choose else ((false, ContinuousMap.const _ pole), (fun _ => 0, fun _ _ => 0))
  have hk : ∀ n, (k n).1.1 = true → ∃ D, e D = n ∧ k n = K D := by
    intro n hn
    by_cases h : ∃ D, e D = n
    · exact ⟨h.choose, h.choose_spec, dite_eq_left h⟩
    · have : k n = ((false, ContinuousMap.const _ pole), (fun _ => 0, fun _ _ => 0)) := dite_eq_right h
      rw [this] at hn; exact absurd hn (by simp)
  have hk' : ∀ D, k (e D) = K D := fun D => by
    have h : ∃ D', e D' = e D := ⟨D, rfl⟩
    have h1 : k (e D) = K h.choose := dite_eq_left h
    rw [h1, he h.choose_spec]
  -- the last chamber
  obtain ⟨f₀, y₀, a1, a2, a3, a4, a5, a6⟩ := code_dom (p := p) hI o hD₀
  have b0 : f₀ o0 = D₀.enter := congrArg Chamber.enter a1
  have b1 : f₀ o1 = D₀.leave := congrArg Chamber.leave a1
  have hT := trm_of a2 hw
  rw [a6] at hT
  obtain ⟨x, hx⟩ := (trm_iff hI hE (fre_ne a5)).1 hT
  have hwo : w.ordered := hw.1.1
  refine ⟨(((β, E), (I.nearestBase A .right, I.nearestBase A .left)), (((f₀, y₀), (w, x)), k)), ?_, ?_⟩
  · refine
      { lk := hβ
        rdg := hE
        bas := fun hs => by
          subst hs
          exact (bas_iff hI.2.2.2.2.2.2.1 hβ (o.1 true).2.1).2 ⟨rfl, rfl⟩
        act := fun n hn => by
          obtain ⟨D, -, h⟩ := hk n hn
          show Cht I A s (k n).1.2 ∧ (k n).1.2 o1 ∉ I.oneEdge; rw [h]; exact k3 D
        last := ⟨a3, by rw [show f₀ o1 = _ from b1]; exact hlast.2⟩
        fre := a5
        sep := fun n m hnm hn hm hin => ?_
        cov := fun i hi => ?_
        pts := fun n hn => by
          obtain ⟨D, -, h⟩ := hk n hn
          show Pts I A s ((k n).1.2 o0) (ext (k n).1.2) (k n).2.1; rw [h]; exact k4 D
        ptl := a4
        trm := hx }
    · obtain ⟨D, h1, h⟩ := hk n hn
      obtain ⟨D', h1', h'⟩ := hk m hm
      change InH (k m).1.2 ((k n).1.2 oi) at hin
      rw [h, h', inH_iff, k2 D'] at hin
      have h2 : (K D).1.2 oi ∈ D.1.U := by
        rw [← k2 D, ← ext_eq _ oi.2]; exact ⟨_, oi_mem, rfl⟩
      have h3 := same_marks hI o D.2 D'.2 (comp_same D.2.1.1 D'.2.1.1 h2 hin)
      exact hnm (by rw [← h1, ← h1', Subtype.ext h3])
    · have hz : (qd i).re ∈ Ioo 0 I.modulus := by
        obtain ⟨⟨z, hz, e⟩, -⟩ := hi
        rwa [← show z = qd i from OnePoint.coe_injective e]
      rcases in_listed hI o hlast hz hi.2 with h | ⟨D, hD, h⟩ | h
      · exact .inl (inH_iff.2 (by rw [a1]; exact h))
      · refine .inr (.inl ⟨e ⟨D, hD⟩, ?_, ?_⟩)
        · show (k (e ⟨D, hD⟩)).1.1 = true; rw [hk']; exact k1 _
        · show InH (k (e ⟨D, hD⟩)).1.2 _; rw [hk', inH_iff, k2]; exact h
      · exact .inr (.inr h)
  · refine
      { flw := fun n hn => by
          obtain ⟨D, -, h⟩ := hk n hn
          show Flw p.q ν (ext (k n).1.2) (wd p s I ((k n).1.2 o0) (k n).2.1) fun B => uni ((k n).2.2, B)
          rw [h]; exact k5 D
        ind := ?_
        rst := ?_
        bef := fun n m hnm hn hm => ?_
        ord := hord }
    · refine (free_iff (ν := ν) (fun n => (k n).1.1 = true) (fun n B => (B.between ((k n).1.2 o0) ((k n).1.2 o1), uni ((k n).2.2, B)))
        (Curve.const pole, uni (fun _ _ => 0, Curve.const pole))).2 ?_
      choose r hr hr' using fun n : {n // (k n).1.1 = true} => hk n.1 n.2
      have hinj : Function.Injective r := fun n m h => Subtype.ext (by rw [← hr n, ← hr m, h])
      refine (iIndepFun_congr fun n => ?_).1 (hind.precomp hinj)
      filter_upwards [k6 (r n)] with B hB
      show ((r n).1.piece B, G (r n).1 B) = (B.between ((k n.1).1.2 o0) ((k n.1).1.2 o1), uni ((k n.1).2.2, B))
      rw [hr' n, hB, ← k2 (r n)]; rfl
    · have hF : (inChart D₀.chart (chordal p.q w)).map (fun B => B.through I.oneEdge) = Lw p.q I.modulus f₀ w := by
        rw [law_same hq hwo a2, lw_eq a5 hwo]
      have h1 : Given ν (fun B => B.through {D₀.enter}) (fun B => B.after (B.through {D₀.enter})) (fun _ => Lw p.q I.modulus f₀ w) := by
        rw [← hF]; exact hgiv
      have h2 := ((given_iff (upto_meas measurable_id measurable_const) (past_meas measurable_id measurable_const)).1 h1).2
      show Rst p.q I.modulus ν f₀ w
      unfold Rst; rw [b0]; exact h2
    · obtain ⟨D, h1, h⟩ := hk n hn
      obtain ⟨D', h1', h'⟩ := hk m hm
      show ∀ᵐ B ∂ν, (ch (k n).1.2).prior (ch (k m).1.2) B ∨ (ch (k m).1.2).prior (ch (k n).1.2) B
      rw [h, h', k2, k2]
      exact hpri.mono fun B hB => hB D.1 D.2 D'.1 D'.2 fun h3 => hnm (by rw [← h1, ← h1', Subtype.ext h3])

end IGBlueprint.Lib.N78_Mhg
