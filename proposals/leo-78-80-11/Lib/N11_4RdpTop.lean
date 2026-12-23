import IGBlueprint.Lib.N11_4RdpCmp
import IGBlueprint.Lib.N11_4RdpPrb
import IGBlueprint.Lib.N11_4RdpKey
import IGBlueprint.Lib.N11_4RdlDefs
import IGBlueprint.Lib.N11_4RdrKer
import IGBlueprint.Lib.N11_4GekTop

/-!
# Node 11.4, `DepPart`: the assembly

`dep_on`: the departure for any set `W` of walks of the test between whose shields the box is met. `depPart_of_steps`: `DepPart AdmUsedK`
from `RearStep` and `AgreeStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Rdp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_3Fin
open IGBlueprint.Lib.N11_4Ext IGBlueprint.Lib.N11_4Rdl

/-- The weights of the redrawn chord. -/
def wt (k : ℝ) (p : Profile) : Side → ℝ := fun s => s.select (p.redrawWeight k .left) (p.redrawWeight k .right)

def wB (k : ℝ) (p : Profile) : ℝ := |p.redrawWeight k .left| + |p.redrawWeight k .right|

/-- The region between the shields meets the bottom box. -/
def Meets (k : ℝ) (p : Profile) (J₀ : Junction) (D₀ : ℝ) (w : Walks) : Prop :=
  ((dz J₀ (redrawData k p (shields w)) D₀).region ∩ (box₀ J₀).box.area).Nonempty

/-- The redrawn chord as a departure. -/
def dep (k : ℝ) (p : Profile) (D₀ : ℝ) (w : Walks) : DepChord := ⟨D₀, redrawData k p (shields w), flanks w⟩

theorem arc (w : Walks) (t : Side) : walkArc w t false = flanks w t := by cases t <;> rfl

section
variable {k : ℝ} {p : Profile} {L D D₀ D₁ : ℝ} {A : Scheme} {J₀ J₁ : Junction} {C : Copy A} {w w' : Walks}

theorem dep_ok (hk : ordinary k) (hp : p.valid) (hB : Based p L A J₀ J₁) (ht : Tied p L J₀ J₁ C D D₀ D₁) (hw : w ∈ C.wTest p L D)
    (hm : Meets k p J₀ D₀ w) : (dep k p D₀ w).OK J₀ .redraw (wt k p) 1 (wB k p) :=
  Crl.between_ok hB.bot hw.1.1 (redraw_good hk hp hw.1.1).1
    (Rdm.flanks_tied hB.ends.ok₀ hB.lab₀ hB.prof hB.bot hB.len ht.edge₀ ht.deep₀ hw.1 (hw.2 .bottom)) hm

/-- **Walks with the same missing ends whose records match have shields which match.** -/
theorem flanks_match (hL : 0 < L) (hA : ∀ e, (A e).valid p e L) (hD : 40 * L < D) {R : ℝ} (hw : w ∈ C.wTest p L D)
    (hw' : w' ∈ C.wTest p L D) (he : (recEnds C p L D w).2 = (recEnds C p L D w').2)
    (hm : matchWalks C p L D R (recEnds C p L D w).1 (recEnds C p L D w').1) (t : Side) :
    OrderedMatch (End.bottom.near (C.shieldHeight L D .bottom - R)) (flanks w t) (flanks w' t) := by
  have cuts : ∀ v ∈ C.wTest p L D, ∃ θ : End → ℝ, (∀ e, LastIn (e.outward (walkArc v t false)) (C.wCut p L D t false e) (θ e)) ∧
      ∀ u ∈ Icc 0 (θ .bottom), ∀ u' ∈ Icc 0 (θ .top), (walkArc v t false).run u ≠ (walkArc v t false).rev.run u' := by
    rintro v ⟨hv, hok⟩
    have h : ∀ e, ∃ θ, LastIn (e.outward (walkArc v t false)) (C.wCut p L D t false e) θ ∧
        ∀ u ∈ Icc 0 θ, low 0 (turned e (walkArc v t false) u) := by
      intro e
      have hd : 40 * L < C.shieldHeight L D e := hD.trans_le ((height_ge C hL D false e).trans (le_max_left _ _))
      have hc := walk_cut (A := A e) hL hd (C.h e) (fun s h => (hA e).2.1 (C.h e) s h) hv (hok e) t false
      unfold Copy.wCut Copy.edges
      dsimp only
      split_ifs with k
      · exact hc.1 k
      · exact hc.2 k
    choose θ hθ using h
    exact ⟨θ, fun e => (hθ e).1, sep_of_low θ fun e => (hθ e).2⟩
  obtain ⟨θ, h1, h2⟩ := cuts w hw
  obtain ⟨θ', h1', h2'⟩ := cuts w' hw'
  have h3 := (hm .bottom).1 t false
  rw [show (recEnds C p L D w).1 = w.record (C.wCut p L D) from rfl, show (recEnds C p L D w').1 = w'.record (C.wCut p L D) from rfl,
    Walks.record, Walks.record, walk_all, walk_all] at h3
  have h4 : (walkArc w t false).ends (C.wCut p L D t false) = (walkArc w' t false).ends (C.wCut p L D t false) :=
    congrFun (congrFun he t) false
  rw [← arc, ← arc]
  exact restore_match (hw.1.2 t false).1 (hw'.1.2 t false).1 _ _ θ θ' h1 h1' h2 h2' h4 h3

theorem agrees_self {d : ChordData} (hd : d.good) (Z : Region) : d.agrees d Z := by
  have key : ∀ u ∈ closure half \ half, d.f u ∈ Z → d.matchesAt d u := fun u hu _ => by
    refine ⟨u, hu, rfl, sameReading_boundary d hu.1 hu.2, ?_⟩
    have hi : InjOn d.f half := hd.2.1.1.2.2.1.injOn
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h := Classical.epsilon_spec (p := fun x => x ∈ half ∧ d.f x = d.f z) ⟨z, hz, rfl⟩
    exact (hi h.1 hz h.2).symm
  exact ⟨rfl, key, key⟩

/-- **The records of the front of the redrawn chord are a finite kernel in the record of the walks and their missing ends.** -/
theorem true_kernel (hk : ordinary k) (hp : p.valid) {F : BoxData} {N : ℕ} {H : ℝ} (hF : F.valid N H) (h : ℝ) :
    ∃ κ : Kernel Rec BoxRecord, IsFiniteKernel κ ∧ ∀ z : Rec, usable (shields (restoreWalks z.1 z.2)) →
      κ z = recLaw F k (zoomData .bottom h (redrawData k p (shields (restoreWalks z.1 z.2)))) := by
  obtain ⟨R, hR⟩ := N7_4Fin.rdk_two hk hp
  have := hR.fin
  have ms : Measurable fun z : Rec => shields (restoreWalks z.1 z.2) := N9_4Fin.measurable_shields.comp (N11_4Rdr.meas_restoreWalks measurable_fst measurable_snd)
  refine ⟨((((R.comap _ ms).map (zoomEnd .bottom h)).restrict (meas_start hF)).map F.box.toW).map (rec0 F), inferInstance, fun z hz => ?_⟩
  obtain ⟨M, hM⟩ := N12_1Fin.usable_gp hz
  rw [Kernel.map_apply _ (meas_rec0 hF), Kernel.map_apply _ (meas_toW' hF), Kernel.restrict_apply, Kernel.map_apply _ (meas_zoom _ _),
    Kernel.comap_apply, ← hR.eq _ (N7_4Fin.gp_d2 hM), ← redrawData_law, ← zoom_law' hk (redraw_good hk hp hz).1]
  rfl

end

/-- What the departure comparison gives for the junction, once and for all copies. -/
theorem dep_on (hRear : RearStep) (hAg : AgreeStep) {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) {L : ℝ} (hL : 64 ≤ L)
    {A : Scheme} (hA : N11_4Gek.AdmUsedK p L A) {J₀ J₁ : Junction} (hB : Based p L A J₀ J₁) :
    ∃ (M Dm : ℝ) (Q : Copy A → ℝ → DepData), 0 < M ∧
      (∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ → ∀ W : Set Walks, W ⊆ C.wTest p L D →
        (∀ w ∈ W, Meets k p J₀ D₀ w) → DepHoldsOn W (Q C D) C p k L D J₀ D₀ M) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ →
        ∀ W : Set Walks, W ⊆ C.wTest p L D → (∀ w ∈ W, Meets k p J₀ D₀ w) → DepNearOn W (Q C D) C p k L D J₀ R ε := by
  have ok := hB.ends.ok₀
  have L0 : 0 < L := by linarith
  have eL := hB.len
  have ep := hB.prof
  have eb := hB.bot
  have val : ∀ e, (A e).valid p e L := fun e => hA.1.1.1.1 e
  have hr : ∀ s, -2 < wt k p s := fun s => by
    cases s
    exacts [Crl.redrawWeight_gt hk hp .left, Crl.redrawWeight_gt hk hp .right]
  have site : (∃ s, J₀.e.wallValue (J₀.p.wall s) ≠ 0) → Rom.Site J₀ .redraw := fun h0 => by
    refine ⟨ok, ?_, ?_, by simp, trivial, h0, hB.used₀, ?_⟩
    · rw [hB.lab₀, ep, eb, eL]; exact hA.kept.1.guarded .bottom
    · rw [hB.lab₀, ep, eb, eL]; exact hA.2 .bottom
    · have : N11_4Protected.ShieldsUsed J₀.A J₀.p J₀.e := by rw [hB.lab₀, ep, eb]; exact hA.1.2 .bottom
      exact this _ _ _ _ _ ok.fits
  obtain ⟨N, B, δ, H, c, hB0, hδ, hH, hc, hv, alt, place, ma, hx⟩ :=
    compare hRear ok (by rw [eL]; exact hL) hB.used₀ site hk hr 1 (wB k p)
  set F : BoxData := box₀ J₀ with hF
  have hv : N11_4R.boxValid F N H := hv
  have hvF := N11_3Rmu.valid_of_boxValid hv
  obtain ⟨_, M₀, _, hM₀, -, hd⟩ := N11_3Rmu.n11_3WU k δ B H hk hδ hB0 hH N (wt k p) hr F hv
    (Crl.launch_far hv (ok.models.midInner J₀.i))
  obtain ⟨hfin, hnear, hclose⟩ := departure_front (N11_3Rmu.departuresW_of_U hd)
  obtain ⟨e, he, heq⟩ := rec_kernel hk hvF
  -- the data of one copy
  let key : Copy A → ℝ → Rec → Key := fun C D z => (fun s => J₀.nearArc (C.shieldHeight L D .bottom) (flanks (restoreWalks z.1 z.2) s), default)
  have mkey : ∀ C D, Measurable (key C D) := fun C D => (measurable_pi_iff.2 fun s => (N11_4Rdr.meas_nearArc J₀ _).comp
    ((N11_4Rdr.meas_flanks s).comp (N11_4Rdr.meas_restoreWalks measurable_fst measurable_snd))).prodMk measurable_const
  choose κ fκ hκ using fun (C : Copy A) (D : ℝ) => true_kernel (k := k) (p := p) hk hp hvF (C.height L D true .bottom)
  choose E g fE E1 mg bg hEg using fun (C : Copy A) (D : ℝ) =>
    dep_pack (κ C D) (e.comap alt ma) (mkey C D) (F.base k) hM₀.le
  let Q : Copy A → ℝ → DepData := fun C D => ⟨(E C D).comap (fun q => (key C D q.1, q.2)) (((mkey C D).comp measurable_fst).prodMk measurable_snd),
    g C D, inferInstance, mg C D⟩
  -- the comparison of a walk
  have walk : ∀ (C : Copy A) (D D₀ D₁ : ℝ), 40 * L + 1 ≤ D → Tied p L J₀ J₁ C D D₀ D₁ → ∀ w ∈ C.wTest p L D, Meets k p J₀ D₀ w →
      ∃ X : Comparison 1, departureW F X (wt k p) N B δ H ∧ X.before.d = (dep k p D₀ w).zoomed J₀ .redraw ∧
        X.alt.d = alt (key C D (recEnds C p L D w)) ∧ X.alt.d.good ∧
        (∀ i, EqOn (X.before.place i) (place (key C D (recEnds C p L D w)) i) withRails) ∧
        κ C D (recEnds C p L D w) = recLaw F k X.before.d ∧ (e.comap alt ma) (key C D (recEnds C p L D w)) = recLaw F k X.alt.d ∧
        Near (2 * M₀) (recLaw F k X.before.d) (recLaw F k X.alt.d) ∧
        (recLaw F k X.alt.d).map Prod.fst ≤ ENNReal.ofReal (Real.exp M₀) • F.base k ∧
        ENNReal.ofReal c • F.base k ≤ (recLaw F k X.alt.d).map Prod.fst ∧ frontLaw F k X.before.d = frLaw k p J₀ D₀ w := by
    intro C D D₀ D₁ hD ht w hw hm
    have rw0 : restoreWalks (recEnds C p L D w).1 (recEnds C p L D w).2 = w := restore_walks L0 val C (by linarith) w hw
    obtain ⟨X, a1, a2, a3, a4, a5, a6, a7⟩ := hx _ (dep_ok hk hp hB ht hw hm)
    have ek : (dep k p D₀ w).key J₀ = key C D (recEnds C p L D w) := by
      show (_, _) = (_, _)
      rw [rw0, ht.deep₀]
      rfl
    have a1 : departureW F X (wt k p) N B δ H := a1
    rw [ek] at a3 a6
    have hbef : X.before.d = zoomData .bottom (C.height L D true .bottom) (redrawData k p (shields w)) := by
      rw [a2, ht.hgt₀, ← eb]
      rfl
    obtain ⟨n1, n2, -⟩ := hnear X a1 a4
    refine ⟨X, a1, a2, a3, a5, a6, ?_, ?_, Near.map ⟨n1, n2⟩ (meas_rec0 hvF), ?_, ?_, ?_⟩
    · rw [hκ C D _ (by rw [rw0]; exact hw.1.1), rw0, hbef]
    · rw [a3, ← heq _ (a3 ▸ a5)]
      rfl
    · rw [recLaw_fst hvF]
      exact (front_cross hvF hd a1 a4).1
    · rw [recLaw_fst hvF]
      exact a7
    · rw [a2]
      rfl
  set M : ℝ := max (3 * M₀) (1 / (c * Real.exp (-M₀))) with hM
  have cpos : 0 < c * Real.exp (-M₀) := by positivity
  have M0 : 0 < M := lt_max_of_lt_left (by linarith)
  refine ⟨M, 40 * L + 1, Q, M0, fun C D D₀ D₁ hD ht W hW hm => ?_, fun ε hε => ?_⟩
  · refine ⟨hfin, fun z => (bg C D z).trans (le_max_left _ _), fun z => E1 C D _, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
    · obtain ⟨X, -, -, -, -, -, b1, b2, b3, b4, b5, b6⟩ := walk C D D₀ D₁ hD ht w (hW hw) (hm w hw)
      obtain ⟨h1, h2, h3, -⟩ := hEg C D (recEnds C p L D w) (by rw [b2]; exact b4) (by rw [b1, b2]; exact b3)
      refine (h3 c (by rw [b2]; exact b5)).mono fun q hq => le_trans ?_ hq
      rw [div_le_iff₀ M0, ← div_le_iff₀' cpos]
      exact le_max_right _ _
    · obtain ⟨X, -, -, -, -, -, b1, b2, b3, b4, b5, b6⟩ := walk C D D₀ D₁ hD ht w (hW hw) (hm w hw)
      obtain ⟨h1, h2, h3, -⟩ := hEg C D (recEnds C p L D w) (by rw [b2]; exact b4) (by rw [b1, b2]; exact b3)
      have h4 := recLaw_adm (k := k) hvF X.alt.d
      rw [← b2, h1] at h4
      exact (Measure.ae_ennreal_smul_measure_iff (ex_ne M₀)).1 h4 |>.mono fun x hx => hx.2.2
    · obtain ⟨X, -, -, -, -, -, b1, b2, b3, b4, b5, b6⟩ := walk C D D₀ D₁ hD ht w (hW hw) (hm w hw)
      obtain ⟨h1, h2, h3, -⟩ := hEg C D (recEnds C p L D w) (by rw [b2]; exact b4) (by rw [b1, b2]; exact b3)
      rw [← b6, ← recLaw_front hvF, ← b1, h2]
      rfl
  · obtain ⟨R₁, hR₁, hcl⟩ := hclose ε hε
    filter_upwards [eventually_gt_atTop (L + H + R₁ + 20 * L)] with R hR C D D₀ D₁ hD ht W hW hm w hw w' hw' he' hmt
    obtain ⟨X, a1, a2, a3, a5, a6, b1, b2, b3, b4, -, -⟩ := walk C D D₀ D₁ hD ht w (hW hw) (hm w hw)
    obtain ⟨X', a1', a2', a3', a5', a6', b1', b2', b3', b4', -, -⟩ := walk C D D₀ D₁ hD ht w' (hW hw') (hm w' hw')
    have fm := flanks_match L0 val (by linarith) (hW hw) (hW hw') he' hmt
    set u := C.shieldHeight L D .bottom - R with hu
    have rw0 : ∀ v ∈ W, restoreWalks (recEnds C p L D v).1 (recEnds C p L D v).2 = v := fun v hv =>
      restore_walks L0 val C (by linarith) v (hW hv)
    have hf : ∀ v ∈ W, ∀ s, halfChord (flanks v s) := fun v hv s => arc v s ▸ ((hW hv).1.2 s false).2
    have ekey : key C D (recEnds C p L D w') = key C D (recEnds C p L D w) := by
      refine Prod.ext (funext fun s => ?_) rfl
      show J₀.nearArc _ (flanks (restoreWalks _ _) s) = J₀.nearArc _ (flanks (restoreWalks _ _) s)
      rw [rw0 w hw, rw0 w' hw']
      exact (nearArc_match eb (r := u) (by rw [eL]; linarith) (hf w hw s) (hf w' hw' s) (fm s)).symm
    have ealt : X.alt.d = X'.alt.d := by rw [a3, a3', ekey]
    have hh : C.shieldHeight L D .bottom ≤ h₀ J₀ D₀ + L := by
      rw [ht.deep₀, ← eL]
      show D₀ + ((max J₀.a J₀.b : ℕ) : ℝ) * J₀.L ≤ D₀ + J₀.a * J₀.L + J₀.L
      have hL' : 0 < J₀.L := by rw [eL]; exact L0
      have hab : ((max J₀.a J₀.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le ok.small.1 ok.small.2.1
      have ha0 : (0 : ℝ) ≤ J₀.a := Nat.cast_nonneg _
      nlinarith
    have hag : X.agrees X' R₁ := by
      refine ⟨fun i z hz => (a6 i hz).trans ((by rw [ekey] : place (key C D (recEnds C p L D w)) i z = place (key C D (recEnds C p L D w')) i z).trans
        (a6' i hz).symm), fun t => ?_⟩
      cases t
      · show X.before.d.agrees X'.before.d _
        have h1 := hAg (shields w) (shields w') (hW hw).1.1 (hW hw').1.1 u (fun t => fm t) (p.redrawWeight k .left) (p.redrawWeight k .right)
        have h2 := zoom_agrees (e := .bottom) (h := h₀ J₀ D₀) (r := u) (r' := u - h₀ J₀ D₀) (by ring) h1
        rw [a2, a2']
        have h3 : ∀ v, (dep k p D₀ v).zoomed J₀ .redraw = zoomData .bottom (h₀ J₀ D₀) (Crl.between (p.redrawWeight k .left) (p.redrawWeight k .right) (shields v)) :=
          fun v => by rw [← eb]; rfl
        rw [h3, h3]
        exact N11_1FinDefs.agrees_mono (nearby_sub (fun i => a1.2.1 i) (by rw [hu]; linarith)) h2
      · show X.alt.d.agrees X'.alt.d _
        rw [← ealt]
        exact agrees_self a5 _
    obtain ⟨-, -, -, h4⟩ := hEg C D (recEnds C p L D w) (by rw [b2]; exact b4) (by rw [b1, b2]; exact b3)
    refine ⟨fun q => ?_, h4 _ ekey (by rw [b1', b2']; exact b3') ε ?_⟩
    · show (E C D) (key C D _, q) = (E C D) (key C D _, q)
      rw [ekey]
    · rw [b1, b1']
      exact Near.map (hcl X X' a1 a1' ealt hag) (meas_rec0 hvF)

/-- Where the redrawn chord charges the test, the region between the shields meets the bottom box. -/
theorem meets_live {k : ℝ} (hk : ordinary k) {p : Profile} (h1 : p.one = none) {L D D₀ D₁ : ℝ} {A : Scheme} {J₀ J₁ : Junction}
    (hB : Based p L A J₀ J₁) {C : Copy A} (ht : Tied p L J₀ J₁ C D D₀ D₁) {w : Walks} (hw : w ∈ live C p k L D) :
    Meets k p J₀ D₀ w := by
  have op := Rdm.open_trace hk h1 hw.1.1.1
  obtain ⟨x, hx, hxo⟩ : ∃ x ∈ C.mTest L D true false, x.openTrace ⊆ (redrawData k p (shields w)).region := by
    by_contra hn
    push Not at hn
    exact hw.2 (measure_mono_null hn (ae_iff.1 op))
  have hf := hx.2 .bottom
  rw [ht.lab₀, ht.hgt₀] at hf
  have lab := hB.ends.ok₀.models.midBox J₀.i
  obtain ⟨q, hq, ha⟩ := Rdm.passes_area (hB.ends.ok₀.valid.1 J₀.i).1 hx.1.1 hf.1
  have e3 : (box₀ J₀).box = (J₀.A.mid J₀.i).B := lab.box
  refine ⟨_, ⟨?_, by rw [e3]; exact ha⟩⟩
  obtain ⟨z, hz, rfl⟩ := hxo hq
  exact ⟨z, hz, by show dilation _ _ = _; rw [hB.bot]⟩

/-- **`DepPart` from the two open steps.** -/
theorem depPart_of_steps (hRear : RearStep) (hAg : AgreeStep) {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (h1 : p.one = none) :
    DepPart N11_4Gek.AdmUsedK k p := by
  filter_upwards [eventually_ge_atTop (64 : ℝ)] with L hL A hA J₀ J₁ hB
  obtain ⟨M, Dm, Q, hM, H, N⟩ := dep_on hRear hAg hk hp hL hA hB
  refine ⟨M, Dm, Q, hM, fun C D D₀ D₁ hD ht => ?_, fun ε hε => (N ε hε).mono fun R hR C D D₀ D₁ hD ht _ =>
    hR C D D₀ D₁ hD ht _ (fun w hw => hw.1) fun w hw => meets_live hk h1 hB ht hw⟩
  obtain ⟨a, b, c, d, e, f⟩ := H C D D₀ D₁ hD ht (live C p k L D) (fun w hw => hw.1) fun w hw => meets_live hk h1 hB ht hw
  exact ⟨a, b, c, d, e, f⟩

end IGBlueprint.Lib.N11_4Rdp
