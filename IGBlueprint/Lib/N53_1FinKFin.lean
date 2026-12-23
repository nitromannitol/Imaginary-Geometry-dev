import IGBlueprint.Lib.N53_1FinKGds
import IGBlueprint.Lib.N53_1FinKLaw
import IGBlueprint.Lib.N53_1FinEOnc
import IGBlueprint.Lib.N36_2FinVis

/-!
# Node 53.1, `HostStep`: the flow paths of a label bound its past

`HostStepR`: `HostStepC` for a carrier with the two properties `Rigid` and `Reads`. `gds_ae`: the data of 'N53_1FinKGds' hold for almost every field of the plane.
`hostStepR`: the statement for the field of the half-plane. The input is the open node 34.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (sd crv plaw Nice)
open IGBlueprint.Lib.N32_1Fin (World pth rays)
open IGBlueprint.Lib.N32_3Fin (ctr seeds id_law)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites Open34_4 act lawAt law_ac)
open IGBlueprint.Lib.N36_2Fin (ang Wp stp Two rwa' dsa inR Once)
open IGBlueprint.Lib.N36_2Fin.Fie (rw')
open IGBlueprint.Lib.N43_1Fin (Basis ratW half_greenian)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)
open IGBlueprint.Lib.N48_1Fin (pairG)
open IGBlueprint.Lib.N48_2Fin (Sc Env cB lE lb gG)
open IGBlueprint.Lib.N48_4Fin (Chd)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads Carrier)

/-- **The flow paths of a label bound its past**: `HostStepC` for a carrier with the properties `Rigid` and `Reads`. -/
def HostStepR : Prop := ∀ (K : ℝ) (G : HGraph), Inp K G → ∀ S : Set Sample, Carrier (dual K) S → Rigid (dual K) S →
  (∀ p ∈ S, Reads (dual K) p.1 p.2.2) → ∀ {ι : Type} [Countable ι] (q : ℕ → ℂ) (w : ι → Window × Window), denseList hWin q → Basis (points hWin) w →
    ∀ n, ∀ᵐ h ∂UU K, HostGoodC K G S q w (q n) h

variable {ι : Type} {K : ℝ} {G : HGraph} {S : Set Sample} {q : ℕ → ℂ} {w : ι → Window × Window} {x : ℂ}
  {F : WPField (sd (dual K)).r → PlaneRay} {qq : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- The field of the disk at the mark. -/
abbrev om (K : ℝ) (qq : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (b i : ℕ) (h : PlaneField) : HField := rw' (dual K) (qq b) qq L R i h

/-- What holds in the plane. -/
theorem plane_ae [Countable ι] (E : Env K G F qq L R) (hr : range qq = seeds 0)
    (hq : denseList hWin q) (hw : Basis (points hWin) w) (b i : ℕ) : ∀ᵐ h ∂plaw (sd (dual K)),
      (World (dual K) (rays F (π / 2) h) (rays F (-π / 2) h) (range qq) ∧ N32_2Fin.Full (rays F (π / 2) h) (rays F (-π / 2) h) (range qq) (ctr (dual K) h) (ctr (dual K) h).through) ∧
      (∀ m, (∃ j : ℤ, L m h = ((rays F (π / 2) h (qq m)).addIndex j).sequence) ∧ ∃ j : ℤ, R m h = ((rays F (-π / 2) h (qq m)).addIndex j).sequence) ∧
      (∀ e : Side, ∀ v ∈ range qq, N31_7Fin.Fork (pth (e.select (rays F (π / 2) h) (rays F (-π / 2) h)) v) (pth (e.select (rays F (π / 2) h) (rays F (-π / 2) h)))) ∧
      (h ∈ inR (dual K) (qq i) (qq b) → ∀ (e : Side), ∀ u ∈ range qq, ∀ i₂ : Wp, u ∈ points (ratW _ i₂).1 →
        closure (points (ratW _ i₂).2) ⊆ points ((dsa (dual K) (qq i) (qq b) (L i h) (R i h)).window (qq i)) →
        Pcs (stp (e.select (rays F (π / 2) h) (rays F (-π / 2) h) u) (ratW _ i₂).1 u) fun p : Ix q w =>
          (cds (dual K) (ang e) q w (rwa' (dual K) (qq i) (qq b) (L i) (R i) h) p).map ((dsa (dual K) (qq i) (qq b) (L i h) (R i h)).chartAt (qq i))) := by
  have hk := E.flow
  have B := E.base b
  have T : ∀ m, Two (dual K) (qq m) (L m) (R m) := fun m => ⟨(B.left m).2, (B.right m).2⟩
  filter_upwards [N32_3Fin.good_ctr hk E.ver 0, ae_all_iff.2 fun m => N28_4Fin.sample_ray hk E.ver (id_law (dual K)) ((T m).1.ray hk),
    ae_all_iff.2 fun m => N28_4Fin.sample_ray hk E.ver (id_law (dual K)) ((T m).2.ray hk), ae_all_iff.2 fun e : Side => N36_2Fin.forks_ae hk E.ver (ang e),
    ae_all_iff.2 fun e : Side => N36_2Fin.read_ae hk E.ver (ang e) qq, str_cell E.wide E.h4 hk B.sites T i (qq b) qq hq hw] with h a1 a2 a3 a4 a5 a6
  rw [← hr] at a1
  refine ⟨a1, fun m => ⟨a2 m, a3 m⟩, fun e v hv => ?_, fun hin e u hu i₂ hi hc => ?_⟩
  · have := a4 e v (hr ▸ hv)
    cases e <;> exact this
  · obtain ⟨m, rfl⟩ := hu
    have h1 := a6 hin m i₂ e hi hc
    have h2 := a5 e i₂ m hi
    have h4 : e.select (rays F (π / 2) h) (rays F (-π / 2) h) (qq m) = rays F (ang e) h (qq m) := by cases e <;> rfl
    rw [h4, ← h2]
    exact h1

/-- The short curves from the label. -/
abbrev sh (K : ℝ) (D : ℕ → TravelDisk) (x : ℂ) (h : HField) (e : Side) (j : ℕ) : Curve := (D j).launch (dual K) (ang e) x h

/-- What holds in the half-plane. -/
theorem half_ae [Countable ι] (hK : narrow K) {D : ℕ → TravelDisk} (hD : ∀ j, (D j).allowed hWin) (hDx : ∀ j, x ∈ points (D j).inside) (hw : Basis (points hWin) w) :
    ∀ᵐ h ∂UU K, (∀ e : Side, (∀ j, (sh K D x h e j).trace ⊆ pt '' closure (points (D j).inside)) ∧
        (∀ i j, (D i).inside ≤ (D j).inside → (sh K D x h e i).Prefix (sh K D x h e j)) ∧
        ∀ p : Ix q w, q p.1.1 = x → ∀ j, (D j).inside ≤ (w p.1.2).1 → (sh K D x h e j).Prefix (cds (dual K) (ang e) q w h p)) ∧
      (∀ (e : Side) (p : Ix q w), LocI (cds (dual K) (ang e) q w h p)) ∧ (∀ e, Pers K q w h e) ∧
      ∀ (e : Side) (p : Ix q w), (cds (dual K) (ang e) q w h p).trace ⊆ half := by
  have hk := N36_2Fin.flw hK.1
  have hm := N36_2Fin.plain_hrm (dual (dual K))
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  have b4 : ∀ᵐ h ∂gffLaw hWin (plainHeights (dual (dual K))).mean, ∀ (e : Side) (p : Ix q w), (cds (dual K) (ang e) q w h p).trace ⊆ half :=
    ae_all_iff.2 fun e => ae_all_iff.2 fun p => (N43_1Fin.ae_trace hk (N36_2Fin.exists_version hk) hHG hHt hHc hm (ang e) (hw.pair p.1.2) p.2).mono
      fun g hg => hg.trans (image_mono ((hw.pair p.1.2).ins.2.trans (subset_closure.trans (hw.pair p.1.2).sub)))
  exact (codes_ae hk hm hD hDx q hw).and ((loc_ae hk (q := q) hw hm).and ((pers_ae hK (q := q) hw hm).and b4))

/-- **The data of a sample hold almost surely.** -/
theorem gds_ae [Countable ι] (E : Env K G F qq L R) (hI : Inp K G) (hr : range qq = seeds 0) (hS : Carrier (dual K) S)
    (hq : denseList hWin q) (hw : Basis (points hWin) w) (hx : x ∈ H) {D : ℕ → TravelDisk} (hD : ∀ j, (D j).allowed hWin) (hDx : ∀ j, x ∈ points (D j).inside) (b i : ℕ) :
    ∀ᵐ h ∂lawAt (dual K) (qq b) qq i, ∃ T : Side → ℂ → Passage,
      Gds K S q w x (fun j => points (D j).inside) (sh K D x (om K qq L R b i h)) qq (qq b) i (om K qq L R b i h) (lE K b qq L R i h) (cB K G b qq L R i h) (L · h) (R · h)
        (rays F (π / 2) h) (rays F (-π / 2) h) (ctr (dual K) h) h (N34_5Fin.sec (dual K) L i h) T := by
  have hk := E.flow
  have B := E.base b
  have T : ∀ m, Two (dual K) (qq m) (L m) (R m) := fun m => ⟨(B.left m).2, (B.right m).2⟩
  have ac : lawAt (dual K) (qq b) qq i ≪ plaw (sd (dual K)) := law_ac i
  have a1 := ac.ae_le (plane_ae E hr hq hw b i)
  have a2 := ac.ae_le (ray_data hk E.ver hS qq)
  have a3 := ac.ae_le (ae_all_iff.2 fun j => cell_reach4 E.wide E.h4 hk B.sites T i (qq b) (hD j) (hDx j) B.sites.dense.1 T)
  have b1 := ae_rw B i (half_ae (q := q) E.nar hD hDx hw)
  have c1 := E.ae_gG b i (chd_cel hI)
  have c2 := E.ae_gG b i (once_pair E.nar E.fill (N48_2Fin.inv_H hx))
  filter_upwards [a1, ac.ae_le B.geo, a2, a3, b1, c1, c2, E.sc_ae b i]
    with h ⟨d1, d2, d3, d4⟩ Gg ⟨Rp', hR, hM⟩ hre ⟨e1, e2, e3, e4⟩ hch hon ⟨hact, hsc⟩
  have hin : h ∈ inR (dual K) (qq i) (qq b) := (Gg.prj_act B.sites i).1 hact
  exact ⟨Rp', {
    W := d1.1, full := d1.2, geo := Gg, eL := fun m => (d2 m).1, eR := fun m => (d2 m).2, ray := hR, meet := hM, fork := d3, pcs := d4 hin
    early := fun j => (hre j hin).imp fun m hm e => (hm e).2
    tr := fun e => (e1 e).1, pre := fun e => (e1 e).2.1, cod := fun e => (e1 e).2.2, loc := e2, pers := e3, half := e4, chd := hch, once := hon
    sc := fun m hm => ⟨_, hsc m hm⟩, mem := (N34_5Fin.mark_lens B.sites Gg hact).2, fit := N36_2Fin.Fie.fit_len B.sites Gg hact
    congr := N36_2Fin.field_congr (dual K) (L i) h, field := rfl }⟩

/-- **The flow paths of a label bound its past.** -/
theorem hostStepR (h4 : Open34_4) : HostStepR := by
  intro K G hI S hS hRg hRd ι _ q w hq hw n
  obtain ⟨qq, hd, hr⟩ := N32_3Fin.exists_list 0
  obtain ⟨F, L, R, E⟩ := N48_2Fin.exists_env hI.narrow h4 hI.fill hd (hr ▸ N32_3Fin.dy_sub 0)
  obtain ⟨b, i, h0⟩ := exists_pos E.base
  have hx : q n ∈ H := hq.1 ⟨n, rfl⟩
  obtain ⟨D, hD, hDx, hU⟩ := shr_disks hx
  refine of_rw (E.base b) i h0 ?_
  filter_upwards [gds_ae E hI hr hS hq hw hx hD hDx b i] with h ⟨T, M⟩
  exact M.good hI.narrow E.wide (E.base b).sites hRg hRd hw rfl hx hU rfl

end IGBlueprint.Lib.N53_1Fin
