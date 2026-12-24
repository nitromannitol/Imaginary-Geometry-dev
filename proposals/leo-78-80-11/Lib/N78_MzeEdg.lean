import IGBlueprint.Lib.N78_MzeWal
import IGBlueprint.Lib.N78_MyuLin
import IGBlueprint.Lib.N78_MyuChd
import IGBlueprint.Lib.N78_MzaArr
import IGBlueprint.Lib.N7_3Pocket
import IGBlueprint.Lib.N8_4FinDn

/-!
# Node 78.1, `EdgeStepJ`: the edge of the observation and the three lines, for one trial

`held_trace`: the auxiliary of the held path is the held seed line, read by `look`; the junk value of `Curve.map` is `junk`, which is excluded by `hju` (see `aux_junk`: its end is one point, and the held path misses it).
`moving_trace`: the observed moving line is the moving seed line with its continuation, read by `look`, and the path after the lens. `edge_ok`: `EdgeOK`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mze
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf
open IGBlueprint.Lib.N78_Mxy (look edgeOf)
open IGBlueprint.Lib.N78_Myu (Ln)
open IGBlueprint.Lib.N77_5FinFst.Len (ex exists_clk)

attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

/-- The value of `Curve.ofFun` at a function which is not continuous. -/
def junk : Curve := Curve.ofRaw (Classical.epsilon fun _ : RawCurve => False)

theorem ofFun_junk {f : ℝ → Sph} (h : ¬ ContinuousOn f I) : Curve.ofFun f = junk := by
  have e : (fun p : RawCurve => ∀ u, p u = f u) = fun _ => False := funext fun p => propext ⟨fun hp => h ?_, False.elim⟩
  · unfold Curve.ofFun junk; rw [e]
  · rw [continuousOn_iff_continuous_domRestrict]
    have : Set.domRestrict I f = p := funext fun u => (hp u).symm
    rw [this]; exact p.continuous

section Trial
variable {e : Exp} {δ : Decor} {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ) {j : Bool} {a b : Passage} (h : orderedLifts a b (pr x j, pr x (!j))) {l : Lens}
  (hl : l.incident a (a.translate 1))
include hB h hl

omit h hl in
/-- The auxiliary is not the junk value, if the held path misses its end. -/
theorem aux_junk (hx : junk.finish ∉ (pr x j).trace ∨ junk.finish = pt 0 ∨ junk.finish = pole) : E3.aux e x γ j ≠ junk := by
  intro e2
  have h8 := (N78_Mxi.arr hB j)
  obtain ⟨-, -, ⟨y, -, hy⟩, -⟩ := hB.2.2.2.2.2.2.1 j
  rw [← e2] at hx
  rcases hx with h1 | h1 | h1
  · exact h1 ⟨_, h8.1, h8.2.1⟩
  · exact Complex.exp_ne_zero _ (OnePoint.coe_injective (hy.symm.trans h1))
  · exact OnePoint.coe_ne_infty _ (hy.symm.trans h1)

/-- **The auxiliary of the held path is the held seed line.** -/
theorem held_trace {lh : Lens} (hlh : lh.incident a (a.translate 1)) (hlk : look lh = look l) (hju : E3.aux e x γ j ≠ junk) {zh : ℂ} {Lh X : Curve} (hLh : Ln zh Lh)
    (ha : E3.aux e x γ j = (Lh.through X.trace).map (atInfinity lh.project)) : (E3.aux e x γ j).trace = look l '' Lh.trace := by
  have e1 := N78_Myu.held_line hB j h hlh hLh ha
  have hc := N78_Mxy.look_cont h.1.1 hl
  by_cases hf : ContinuousOn (atInfinity lh.project ∘ Lh.run) I
  swap
  · exact absurd (e1.trans (ofFun_junk hf)) hju
  have hg : ContinuousOn (look l ∘ Lh.run) I := hc.comp (N17_2Window.continuous_run Lh).continuousOn fun v hv => hLh.shut ⟨v, hv, rfl⟩
  have h1 : EqOn (atInfinity lh.project ∘ Lh.run) (look l ∘ Lh.run) (Ico 0 1) := fun v hv => by
    show atInfinity lh.project (Lh.run v) = look l (Lh.run v)
    rw [← N78_Myu.look_plane hlh.1 (hLh.half hv.1 hv.2), hlk]
  have h2 : EqOn (atInfinity lh.project ∘ Lh.run) (look l ∘ Lh.run) I := by
    refine h1.of_subset_closure hf hg Ico_subset_Icc_self ?_
    rw [closure_Ico zero_ne_one]
  rw [e1, show Lh.map (atInfinity lh.project) = Curve.ofFun (atInfinity lh.project ∘ Lh.run) from rfl, N5_2.trace_ofFun hf, h2.image_eq, image_comp]
  rfl

/-- **The observed moving line**: a point of the open lens is on it if and only if it is read on the seed line or on its continuation. -/
theorem moving_trace {zm : ℂ} {L X C : Curve} (hL : Ln zm L) (hX : X.Simple) (hX1 : X.run 1 = pole) (hXs : X.trace ⊆ closure half) (hJ : N78_Myu.Joined X L)
    (hC : AgreeToBank (afterEnd X L) C L) (htr : l.traversal b.packedLine = X) (ha : E3.aux e x γ (!j) = (L.through X.trace).map (atInfinity l.project)) :
    look l '' (L.trace ∪ C.trace) ⊆ (line e x γ (!j)).trace ∧ L.trace ∪ C.trace ⊆ closure half ∧
      ∀ z ∈ half, look l z ∈ (line e x γ (!j)).trace → z ∈ L.trace ∪ C.trace := by
  have hc := N78_Mxy.look_cont h.1.1 hl
  obtain ⟨-, -, p, q, S⟩ := N78_Mxi.spans h hl
  obtain ⟨φ, ψ, hk⟩ := exists_clk h.2.1
  have hk : N77_5FinFst.Len.Clk (pr x (!j)) b φ ψ := hk
  have hcr := (N77_5Second.triple_of h).2.2.2.2.2.2.2.1 _ hl
  have hM : X.map (look l) = (pr x (!j)).part (φ p) (φ q) := by rw [← htr]; exact N78_Myu.chord_plane h.2.1 hl.1 hcr S hk
  have q1 := hk.mφ S.t1
  have hline := N78_Myu.moving_line hB (!j) hl.1 hc hL hX hX1 hXs hJ hC ha (hk.mφ S.s0).1 (hk.mono S.s0 S.t1 S.lt) q1.2 hM rfl
  obtain ⟨t, t', h0, h1, h2, h3⟩ := hJ
  have hr := N78_Myu.joined_rest hX hX1 h0 h1 h2 h3 hC
  have hCs : C.trace ⊆ closure half := by rw [hr]; exact N78_Myu.part_sub hXs (h0.trans h1).le h2 le_rfl
  have hsub : L.trace ∪ C.trace ⊆ closure half := union_subset hL.shut hCs
  have j1 : L.finish = C.start := by rw [hr, N47_3Fin.run_part_zero]; exact (N78_Myu.ends_joined h3).2
  have hCf : C.finish = pole := by rw [hr, N47_3Fin.run_part_one, hX1]
  have t1 : (L.join C).trace = L.trace ∪ C.trace := N7_3Pocket.trace_join j1
  have hjs : (L.join C).trace ⊆ closure half := t1 ▸ hsub
  have t2 : ((L.join C).map (look l)).trace = look l '' (L.trace ∪ C.trace) := by rw [N61_3Fin.map_trace (hc.mono hjs), t1]
  have j2 : ((L.join C).map (look l)).finish = ((pr x (!j)).part (φ q) 1).start := by
    rw [N7_4.finish_map_of_continuousOn N78_Myu.shut_compact hjs hc, N47_3Fin.run_part_zero, N8_4Fin.finish_join' j1, hCf, hk.run q S.t1,
      N78_Myw.look_of N78_Myw.pole_half]
    exact congrArg expPacked S.exit
  have t3 : (line e x γ (!j)).trace = look l '' (L.trace ∪ C.trace) ∪ (pr x (!j)).run '' Icc (φ q) 1 := by
    rw [hline, N7_3Pocket.trace_join j2, t2, N47_3Fin.trace_part _ q1.1 q1.2 le_rfl]
  refine ⟨t3 ▸ subset_union_left, hsub, fun z hz hm => ?_⟩
  rw [t3] at hm
  rcases hm with ⟨z', hz', e1⟩ | ⟨u, hu, e1⟩
  · rw [look_inj h hl hz (hsub hz') e1.symm]; exact hz'
  · exfalso
    have hu1 : u ∈ I := ⟨q1.1.trans hu.1, hu.2⟩
    have h4 : ex b (ψ u) = look l z := by rw [← hk.run _ (hk.mψ hu1), hk.φψ u hu1, e1]
    have h5 := moving_time h hl S (hk.mψ hu1) (h4 ▸ (look_open h hl hz).1)
    have h6 := hk.mono (hk.mψ hu1) S.t1 h5.2
    rw [hk.φψ u hu1] at h6
    exact absurd hu.1 (not_le.2 h6)

omit hB hl in
theorem paths_eq : (obs e δ x γ).paths.1.trace ∪ (obs e δ x γ).paths.2.trace = (line e x γ j).trace ∪ (line e x γ (!j)).trace := by
  cases j
  · rfl
  · exact union_comm _ _

/-- **`EdgeOK` for one trial.** -/
theorem edge_ok {lh : Lens} (hlh : lh.incident a (a.translate 1)) (hlk : look lh = look l) (hju : E3.aux e x γ j ≠ junk) {zm zh : ℂ} {k : Three} {X : Curve}
    (hL : Ln zm (Ray.limitPath hWin zm k.1)) (hLh : Ln zh (Ray.limitPath hWin zh k.2.2)) (hX : X.Simple) (hX1 : X.run 1 = pole) (hXs : X.trace ⊆ closure half)
    (hJ : N78_Myu.Joined X (Ray.limitPath hWin zm k.1)) (hC : AgreeToBank (afterEnd X (Ray.limitPath hWin zm k.1)) k.2.1 (Ray.limitPath hWin zm k.1))
    (htr : l.traversal b.packedLine = X) (ha : E3.aux e x γ (!j) = ((Ray.limitPath hWin zm k.1).through X.trace).map (atInfinity l.project))
    (hah : E3.aux e x γ j = ((Ray.limitPath hWin zh k.2.2).through X.trace).map (atInfinity lh.project)) : EdgeOK zm zh k (edgeOf l (obs e δ x γ)) := by
  obtain ⟨m1, m2, m3⟩ := moving_trace hB h hl hL hX hX1 hXs hJ hC htr ha
  have h1 := held_trace hB h hl hlh hlk hju hLh hah
  have hlin := (N78_Mxi.arr hB j).2.2
  have hP := paths_eq (e := e) (δ := δ) (γ := γ) h
  have hbef : ∀ v ∈ Ico 0 (arrive e x γ j), (pr x j).run v ∉ (obs e δ x γ).paths.1.trace ∪ (obs e δ x γ).paths.2.trace := fun v hv =>
    N78_Mza.region_off (N78_Mza.before_in (δ := δ) j hB hv)
  have haft : ∀ v ∈ Icc (arrive e x γ j) 1, (pr x j).run v ∈ (obs e δ x γ).paths.1.trace ∪ (obs e δ x γ).paths.2.trace := fun v hv =>
    N78_Mza.lines_of j (N78_Mza.tail_on j hB hv)
  have h0 := (N78_Mxi.arr hB j).1.1
  generalize obs e δ x γ = o at *
  have hE : ∀ z, z ∈ edgeOf l o ↔ z ∈ closure half ∧ (z = pole ∨ look l z ∈ o.paths.1.trace ∪ o.paths.2.trace) := fun _ => Iff.rfl
  have hT : ∀ z, z ∈ threeTrace zm zh k ↔ z ∈ (Ray.limitPath hWin zm k.1).trace ∪ k.2.1.trace ∨ z ∈ (Ray.limitPath hWin zh k.2.2).trace := fun _ => Iff.rfl
  refine ⟨fun z hz => (hE z).2 ?_, fun z hz => (hT z).2 ?_, fun y y' hy hyy => (hE _).2 ⟨N9_8.realPt_mem_closure_half y', Or.inr ?_⟩⟩
  · rw [hP]
    rcases (hT z).1 hz with hz | hz
    · exact ⟨m2 hz, Or.inr (Or.inr (m1 ⟨z, hz, rfl⟩))⟩
    · exact ⟨hLh.shut hz, Or.inr (Or.inl (by rw [hlin, h1]; exact Or.inl ⟨z, hz, rfl⟩))⟩
  · have hzh := hz.2
    rcases ((hE z).1 hz.1).2 with hz | hz
    · exact absurd (hz ▸ hzh) N78_Myw.pole_not_half
    · rw [hP, hlin, h1] at hz
      rcases hz with (⟨z', hz', e1⟩ | ⟨u, hu, e1⟩) | hz
      · rw [look_inj h hl hzh (hLh.shut hz') e1.symm]; exact Or.inr hz'
      · exact absurd ⟨u, ⟨h0.trans hu.1, hu.2⟩, e1⟩ (look_open h hl hzh).2
      · exact Or.inl (m3 z hzh hz)
  · obtain ⟨u, hu, u', hu', hle, e1, e2⟩ := bank_run h hl hyy
    have h3 := ((hE _).1 hy).2.resolve_left (OnePoint.coe_ne_infty _)
    have h4 : arrive e x γ j ≤ u := by
      by_contra hn
      exact hbef u ⟨hu.1, not_le.1 hn⟩ (e1 ▸ h3)
    rw [e2]
    exact haft u' ⟨h4.trans hle, hu'.2⟩

end Trial
end IGBlueprint.Lib.N78_Mze
