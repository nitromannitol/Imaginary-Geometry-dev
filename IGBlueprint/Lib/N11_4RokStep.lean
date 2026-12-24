import IGBlueprint.Lib.N11_4RokMid
import IGBlueprint.Lib.N42_1JoinGeometry

/-!
# Node 11.4: `OkStepA` with a path which is a stub, and the clause on the half plane

`halfStepA`: for every `PlacedBy` the path so far lies in the closed half plane.

`OkStepA` in its words asks too much: `PlacedBy` knows of the path `u` only its trace, its crossing and its end. A path which starts a little way along, runs back to
`0` and goes out again has the same trace, crossing and end, but it is not simple and does not start at `0`; so `ArrChord.OK.path_simple` and `path_base` fail
(`stub_needed`). `PlacedS` is `PlacedBy` and: the path is a stub (simple, from `0` into the half plane). Almost every departure is one
(`stub_ae`). `okStepS`: with this clause the step holds.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Rok

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdr
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.R11w.Rdm IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rgd
open IGBlueprint.Lib.N13_1Fin

/-! ### The words -/

/-- `PlacedBy`, and the path of the departure is a simple path from `0` into the half plane. -/
structure PlacedS {A : Scheme} (C : Copy A) (p : Profile) (k L D : ℝ) (J₀ J₁ : Junction) (D₀ D₁ : ℝ) (w : Walks) (u m : Curve)
    (d : ChordData) (y : Curve) : Prop where
  placed : PlacedBy C p k L D J₀ J₁ D₀ D₁ w u m d y
  stub : Stub (zoomEnd J₀.e (-(h₀ J₀ D₀)) u)

/-- `OkStepA` with `PlacedS` for `PlacedBy`. -/
def OkStepS (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, N11_4Gek.AdmUsedK p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ →
    ∃ Dm : ℝ, ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ → ∀ (w : Walks) (u m : Curve) (d : ChordData) (y : Curve),
      PlacedS C p k L D J₀ J₁ D₀ D₁ w u m d y → FineBy k p J₀ J₁ D₀ D₁ w u m d y

/-- The path so far lies in the closed half plane. -/
def HalfStepA (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, N11_4Gek.AdmUsedK p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ →
    ∃ Dm : ℝ, ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ → ∀ (w : Walks) (u m : Curve) (d : ChordData) (y : Curve),
      PlacedBy C p k L D J₀ J₁ D₀ D₁ w u m d y → (acd J₀ J₁ D₀ D₁ w u m d y).P.trace ⊆ closure half

/-- What the step gives holds only for a simple path from outside the half plane. -/
theorem stub_needed {k : ℝ} {p : Profile} {J₀ J₁ : Junction} {D₀ D₁ : ℝ} {w : Walks} {u m : Curve} {d : ChordData} {y : Curve}
    (h : FineBy k p J₀ J₁ D₀ D₁ w u m d y) :
    ((zoomEnd J₀.e (-(h₀ J₀ D₀)) u).join m).Simple ∧ ((zoomEnd J₀.e (-(h₀ J₀ D₀)) u).join m).start ∉ half :=
  ⟨h.ok.path_simple, h.ok.path_base⟩

/-- Almost every departure of the redrawn chord is a stub. -/
theorem stub_ae {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (h1 : p.one = none) {S : Shields} (hS : usable S) {J₀ : Junction}
    (ok₀ : J₀.OK) (D₀ : ℝ) : ∀ᵐ u ∂fr k J₀ (redrawData k p S) D₀, Stub (zoomEnd J₀.e (-(h₀ J₀ D₀)) u) := by
  obtain ⟨hg, hl, hla, hgo⟩ := redraw_good hk hp hS
  exact (N11_4Pok.departure hk hg hl hla hgo ((redraw_inner hk h1 hS).mono fun c hc => hc.1) ok₀ D₀).mono fun u hu => hu.2.1

/-! ### The proofs -/

/-- The end of the arc lies in the half plane. -/
theorem fin_half {J₁ : Junction} (hJ : J₁.OK) {h : ℝ} {m : Curve} (hv : (zoomEnd J₁.e h m).finish ∈ (box₁ J₁).box.v) : m.finish ∈ half := by
  have e : (zoomEnd J₁.e h m).finish = dilation (Real.exp (-(J₁.e.sign * h))) m.finish :=
    N62_6Fin.finish_map' (cont_zoom J₁.e h).continuousOn
  have h1 := (area_high hJ (image_mono (fun _ h => h.1) hv : (zoomEnd J₁.e h m).finish ∈ (box₁ J₁).box.area)).1
  rw [e] at h1
  exact (dilationHomeo_mem_half (Real.exp_pos _) _).1 h1

/-- **The clause on the half plane**, in the quantifiers of `OkStepA`. -/
theorem halfStepA (k : ℝ) (p : Profile) : HalfStepA k p := by
  refine Eventually.of_forall fun L A hA J₀ J₁ hB => ⟨0, fun C D D₀ D₁ hD T w u m d y P => ?_⟩
  obtain ⟨hw, hdep, hm, G, -⟩ := P
  obtain ⟨-, hPc, -⟩ := dep_facts hw.1.1 hdep
  have hreg : d.region ⊆ half := hdep.2.1.2.2
  have hj : (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).finish = m.start := by
    rw [hm.start]
    exact hdep.2.2.1.symm
  rintro q hq
  have hq' : q ∈ (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).trace ∪ m.trace := by
    rw [← IGBlueprint.Lib.N42_1JoinGeometry.trace_join hj]
    exact hq
  rcases hq' with h | ⟨s, hs, rfl⟩
  · exact hPc h
  rcases hs.1.eq_or_lt with h0 | h0
  · rw [← h0]
    exact hPc ⟨1, ⟨zero_le_one, le_rfl⟩, hj⟩
  rcases hs.2.eq_or_lt with h1 | h1
  · rw [h1]
    exact subset_closure (fin_half hB.ends.ok₁ hm.finish)
  · exact subset_closure (hreg (hm.inside ⟨s, ⟨h0, h1⟩, rfl⟩))

/-- **`OkStepA` for the paths which are stubs.** -/
theorem okStepS {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) : OkStepS k p := by
  refine Eventually.of_forall fun L A hA J₀ J₁ hB => ⟨100 * J₀.L + |J₀.H| + |J₁.H| + 1, ?_⟩
  rintro C D D₀ D₁ hD T w u m d y ⟨⟨hw, hdep, hm, G, hthin⟩, hst⟩
  have E := hB.ends
  have hbot := hB.bot
  have htop := hB.top
  have hS : usable (shields w) := hw.1.1
  have h0 := hD.trans T.low₀
  have h1 := hD.trans T.low₁
  have fl₀ := flanks_tied E.ok₀ hB.lab₀ hB.prof hB.bot hB.len T.edge₀ T.deep₀ hw.1 (hw.2 .bottom)
  have fl₁ := flanks_tied E.ok₁ hB.lab₁ (E.profile.symm.trans hB.prof) hB.top (E.scale.symm.trans hB.len) T.edge₁ T.deep₁ hw.1 (hw.2 .top)
  obtain ⟨hreg, hPc, hbase⟩ := dep_facts hS hdep
  set P := zoomEnd J₀.e (-(h₀ J₀ D₀)) u with hP
  have dl : d.launch = P.finish := hdep.2.2.1
  -- the end of the arc
  have hmh : m.finish ∈ half := fin_half E.ok₁ hm.finish
  have hmF : m.finish ∉ ⋃ t, (flanks w t).trace := fun h => by
    obtain ⟨t, ht⟩ := mem_iUnion.1 h
    exact tip_off E.ok₁ htop (fl₁ t) hm.finish hm.central₁ ht
  -- numbers
  have L0 := E.ok₀.pos
  have hLL : J₁.L = J₀.L := E.scale.symm
  have o0 : D₀ ≤ h₀ J₀ D₀ := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) E.ok₀.pos.le)
  have o1 : D₁ ≤ h₁ J₁ D₁ := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) E.ok₁.pos.le)
  have a0 := abs_nonneg J₀.H
  have a1 := abs_nonneg J₁.H
  have b0 := le_abs_self J₀.H
  have bd := depart_bound E.ok₀ hbot (h := h₀ J₀ D₀) (by linarith) hdep.1 hP hPc
  have hfar : Real.exp (max (4 * J₀.L) J₀.H) < Real.exp (h₁ J₁ D₁ - 20 * J₁.L) := by
    refine Real.exp_lt_exp.2 ?_
    rw [hLL]
    exact max_lt (by linarith) (by linarith)
  have ez : ∀ q, dilation (Real.exp (-(J₁.e.sign * h₁ J₁ D₁))) q = dilation (Real.exp (-h₁ J₁ D₁)) q := by
    intro q
    rw [htop]
    show dilation (Real.exp (-(1 * h₁ J₁ D₁))) q = _
    rw [one_mul]
  have ezf : (zoomEnd J₁.e (h₁ J₁ D₁) m).finish = dilation (Real.exp (-h₁ J₁ D₁)) m.finish := by
    rw [← ez]
    exact N62_6Fin.finish_map' (cont_zoom J₁.e (h₁ J₁ D₁)).continuousOn
  have harea : dilation (Real.exp (-h₁ J₁ D₁)) m.finish ∈ (box₁ J₁).box.area := by
    rw [← ezf]
    exact image_mono (fun _ h => h.1) hm.finish
  have hmP : m.finish ∉ P.trace := fun h => by
    obtain ⟨z, e, hz⟩ := bd _ h
    refine (area_high E.ok₁ harea).2 ?_
    rw [e]
    rcases box_far hfar hz with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, h'.trans (by linarith [E.ok₁.pos])⟩
  -- the point on the box, between the shields
  have hq : ∃ q ∈ (redrawData k p (shields w)).region, dilation (Real.exp (-h₁ J₁ D₁)) q ∈ (box₁ J₁).box.area := by
    refine ⟨m.finish, ?_, harea⟩
    have hR : IsComp (half \ ((⋃ t, (flanks w t).trace) ∪ ∅)) (redrawData k p (shields w)).region := by
      rw [union_empty]
      exact Crl.between_region hS
    exact run_region hR (hm.inside.trans hreg) hmh hmF (notMem_empty _) 1 ⟨one_pos, le_rfl⟩
  have M : (mcd J₀ D₀ D₁ w u d).OK J₀ J₁ .redraw (wt k p) (wt k p) (fun s _ => wt k p s) 1 (wB k p) :=
    mid_ok E hbot htop hS (redraw_good hk hp hS).1 h0 h1 fl₀ fl₁ hq hdep hst
  have hrun : ∀ s ∈ Ioc (0 : ℝ) 1, m.run s ∈ d.region := run_region M.region hm.inside hmh hmF hmP
  have hstart : P.start ∉ half := by
    rw [hst.start]
    exact N15_1.pt_notMem_half (z := 0) rfl
  have R := arr_redraw E hbot htop M (fun _ _ => rfl) hst.simple hstart bd hfar hm.simple hm.start hrun hbase
    (by rw [zoom_rev]; exact hm.central₁) (by rw [zoom_rev]; exact hm.crossing₁) (by rw [zoom_rev]; exact hm.center₁) G
  obtain ⟨a, t, Q⟩ := cut_of M.good hm.start hrun hbase G
  have hjtr : (P.join m).trace = P.trace ∪ m.trace := IGBlueprint.Lib.N42_1JoinGeometry.trace_join (by rw [← dl]; exact hm.start.symm)
  refine ⟨R.1, ⟨fun s v hv h => ?_, fun s v hv h => ?_, hthin⟩, R.2⟩
  · have h' : (aft J₁ D₁ d y).f (realPt v) ∉ P.trace ∪ m.trace := by rw [← hjtr]; exact h
    exact Q.flank M.good (M.off_path s) hv h'
  · exact Q.path M.good (flanks_closed _) (M.off_flanks s) hv h

end IGBlueprint.Lib.N11_4Rok

end
