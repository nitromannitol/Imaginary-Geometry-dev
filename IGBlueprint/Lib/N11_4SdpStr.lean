import IGBlueprint.Lib.N11_4SdpPsh
import IGBlueprint.Lib.N11_4RdpAgr
import IGBlueprint.Lib.N11_4SdpRec

/-!
# Node 11.4, the departure of a walk at a boxed end: one strand

`two_ok`: chords of matching environments agree near the box, with the same key. `trueK`: the records of the fronts of the walk, as a kernel
of what is seen. `box_found`: the data of the departure at a boxed end.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sdp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sdj
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Strokes IGBlueprint.Lib.N11_4Ext IGBlueprint.Lib.N11_4Rdp
open IGBlueprint.Lib.N11_4ProtectedStroke (meas_zoom)
open IGBlueprint.R11w

variable {A : Scheme} {Φ : Strand A} {x y y' : Curve} {n : ℕ} {B : ℝ} {μ μ' : Measure Curve} {w w' : Wall} {φ φ' : SphereMap} {V V' : Region}
  {Dm : ℝ}

/-- The constants of the chord of a strand. -/
abbrev ChdOK (Φ : Strand A) (n : ℕ) (B : ℝ) (d : DepChord) : Prop :=
  d.OK Φ.J₀ (.walk Φ.s) (rdg Φ.k Φ.i Φ.s Φ.u) (n + 1) (2 + |B| + |avoid Φ.k|)

theorem region_zoomed (S : AtBox Φ Dm) (K : Carry Φ n B μ x y w φ V) :
    ((chdD Φ x y w φ).zoomed Φ.J₀ (.walk Φ.s)).region = dilation (Real.exp (-(Φ.a.sign * Φ.h Φ.a))) '' V := by
  rw [chd_zoomed S, ← region_dat K.lane, image_image]; rfl

/-- **Chords of environments with one middle, whose walls match near the end.** -/
theorem two_ok (hLn : LaneStep) (S : AtBox Φ Dm) (hx : x ∈ Φ.mids false) (K : Carry Φ n B μ x y w φ V) (K' : Carry Φ n B μ' x y' w' φ' V') {R : ℝ}
    (hR : 40 * Φ.L ≤ R) (hcl : Φ.p.clearEnds (Φ.h Φ.a - R)) (hm : OrderedMatch (Φ.a.near (Φ.h Φ.a - R)) (eta Φ.i Φ.s y) (eta Φ.i Φ.s y')) :
    (chdD Φ x y w φ).key Φ.J₀ = (chdD Φ x y' w' φ').key Φ.J₀ ∧
      ((chdD Φ x y w φ).zoomed Φ.J₀ (.walk Φ.s)).agrees ((chdD Φ x y' w' φ').zoomed Φ.J₀ (.walk Φ.s)) (Φ.J₀.e.near (-R)) ∧
      (ChdOK Φ n B (chdD Φ x y w φ) → ChdOK Φ n B (chdD Φ x y' w' φ')) := by
  have L0 := S.geo.pos
  have hag : ((chdD Φ x y w φ).zoomed Φ.J₀ (.walk Φ.s)).agrees ((chdD Φ x y' w' φ').zoomed Φ.J₀ (.walk Φ.s)) (Φ.J₀.e.near (-R)) := by
    rw [chd_zoomed S, chd_zoomed S, S.based.at_]
    exact zoom_agrees (r := Φ.h Φ.a - R) (by ring) (hLn Φ.a Φ.s _ x _ _ φ φ' V V' K.lane K'.lane _ hm _ _ _ _ (reads_lane K hcl) (reads_lane K' hcl))
  refine ⟨Prod.ext (funext fun t => ?_) rfl, hag, fun h => ?_⟩
  · show Φ.J₀.nearArc _ (flkD Φ x y t) = Φ.J₀.nearArc _ (flkD Φ x y' t)
    unfold flkD
    split_ifs
    · refine arc_match (r := Φ.h Φ.a - R) ?_ K.lane.simple K'.lane.simple K.lane.chord K'.lane.chord (by rw [S.based.at_]; exact hm)
      have : Φ.J₀.deep Φ.D₀ = Φ.h Φ.a := S.ok.tied₀.deep.symm
      show _ < Φ.J₀.deep Φ.D₀ - _
      rw [this, S.based.len]; linarith
    · rfl
  · obtain ⟨q, hq, ha⟩ := h.meets
    refine chd_ok S.based S.ok S.ord S.geo S.boxed hx K' ⟨q, ?_, ha⟩
    have O := S.geo.tube Φ.a (act_box S.boxed).2
    have e1 : (Φ.J₀.box (.walk Φ.s)).F.box = (lbl Φ Φ.a).B := by
      rw [show lbl Φ Φ.a = Φ.J₀.A.edge Φ.J₀.h Φ.s from S.ok.tied₀.edges Φ.s]
      exact (S.based.ok.models.edgeBox Φ.J₀.h Φ.s S.active).box
    have ha' : q ∈ (lbl Φ Φ.a).B.area := e1 ▸ ha
    have hqn : q ∈ Φ.J₀.e.near (-R) := by
      rw [S.based.at_]
      exact near_mono (by linarith) (band_near L0 (O.area ha'))
    have h2 : q ∈ ((chdD Φ x y' w' φ').zoomed Φ.J₀ (.walk Φ.s)).region ∩ Φ.J₀.e.near (-R) := hag.1 ▸ ⟨hq, hqn⟩
    exact h2.1

/-- The chord of a walk is seen in the box if its lane meets the box. -/
theorem meets_kb (S : AtBox Φ Dm) (K : Carry Φ n B μ x y w φ V) :
    (((chdD Φ x y w φ).zoomed Φ.J₀ (.walk Φ.s)).region ∩ (Φ.J₀.box (.walk Φ.s)).F.box.area).Nonempty ↔ (V ∩ Kb Φ).Nonempty := by
  have e1 : (Φ.J₀.box (.walk Φ.s)).F.box = (Φ.J₀.A.edge Φ.J₀.h Φ.s).B := (S.based.ok.models.edgeBox Φ.J₀.h Φ.s S.active).box
  have e2 : dilation (Real.exp (-(Φ.a.sign * Φ.h Φ.a))) = N11_4Rdl.zm Φ.J₀.e (Φ.J₀.deep Φ.D₀) := by rw [S.based.at_, deep_eq S]; rfl
  rw [region_zoomed S K, e1, e2]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, ha⟩
    exact ⟨q, hq, ha⟩
  · rintro ⟨q, hq, ha⟩
    exact ⟨_, ⟨q, hq, rfl⟩, ha⟩

/-- Beside a long middle the chord is one of `DepChord.OK`, if its lane meets the box. -/
theorem long_ok (S : AtBox Φ Dm) (hx : x ∈ Φ.mids true) (K : Carry Φ n B μ x y w φ V) (hm : (V ∩ Kb Φ).Nonempty) :
    ChdOK Φ n B (chdD Φ x y w φ) ∧ LongSide Φ.J₀ Φ.s (chdD Φ x y w φ) := by
  have hx' := mids_sub S.geo hx
  have hl : Φ.J₀.midPiece.X.uses Φ.J₀.e true (zoomEnd Φ.J₀.e (Φ.D₀ + Φ.J₀.midPiece.off) x) := by
    have hf := hx.2 Φ.a
    rw [S.ok.tied₀.label, S.ok.tied₀.height, ← S.based.at_] at hf
    exact hf
  refine ⟨chd_ok S.based S.ok S.ord S.geo S.boxed hx' K ((meets_kb S K).2 hm), ?_⟩
  have e : flkD Φ x y Φ.s.opp = x := ite_eq_right (by cases Φ.s <;> decide)
  show Φ.J₀.midPiece.X.uses Φ.J₀.e true (zoomEnd Φ.J₀.e (Φ.D₀ + Φ.J₀.midPiece.off) (flkD Φ x y Φ.s.opp))
  rw [e]; exact hl

/-! ### The kernel of the true fronts, and the key -/

/-- The records of the fronts of the walk, from what is seen. -/
def trueK (Φ : Strand A) (R : Kernel (Curve × Curve) Curve) {N : ℕ} {H : ℝ} (hF : Φ.F₀.F.valid N H) : Kernel View BoxRecord :=
  ((((R.comap (fun v : View => (resX v, resY Φ.i v)) (meas_resX.prodMk (meas_resY Φ.i))).map (zoomEnd Φ.a (Φ.h Φ.a))).restrict (meas_start hF)).map
    Φ.F₀.F.box.toW).map (rec0 Φ.F₀.F)

theorem trueK_apply (R : Kernel (Curve × Curve) Curve) {N : ℕ} {H : ℝ} (hF : Φ.F₀.F.valid N H) (v : View) : trueK Φ R hF v =
    ((((R (resX v, resY Φ.i v)).map (zoomEnd Φ.a (Φ.h Φ.a))).restrict Φ.F₀.F.startEvent).map Φ.F₀.F.box.toW).map (rec0 Φ.F₀.F) := by
  unfold trueK
  rw [Kernel.map_apply _ (meas_rec0 hF), Kernel.map_apply _ (meas_toW' hF), Kernel.restrict_apply, Kernel.map_apply _ (meas_zoom _ _), Kernel.comap_apply]

instance (R : Kernel (Curve × Curve) Curve) [IsFiniteKernel R] {N : ℕ} {H : ℝ} (hF : Φ.F₀.F.valid N H) : IsFiniteKernel (trueK Φ R hF) := by
  unfold trueK; infer_instance

def keyV (Φ : Strand A) (v : View) : Key := (fun t => Φ.J₀.nearArc (Φ.J₀.deep Φ.D₀) (flkD Φ (resX v) (resY Φ.i v) t), default)

theorem meas_keyV (Φ : Strand A) : Measurable (keyV Φ) := by
  refine (measurable_pi_iff.2 fun t => (N11_4Rdr.meas_nearArc _ _).comp ?_).prodMk measurable_const
  unfold flkD eta
  split_ifs
  · exact measurable_const
  · exact meas_resY Φ.i
  · exact meas_resX

section
variable {R : Kernel (Curve × Curve) Curve} {G : Set (Curve × Curve)} {N : ℕ} {H M₀ c : ℝ} {ν : Kernel Key BoxRecord} {cl : ℝ → ℝ} {v v' : View}

/-- The pass of a view. -/
abbrev PassAt (Φ : Strand A) (n : ℕ) (B : ℝ) (R : Kernel (Curve × Curve) Curve) (v : View) (w : Wall) (φ : SphereMap) (V : Region) : Prop :=
  Carry Φ n B (R (resX v, resY Φ.i v)) (resX v) (resY Φ.i v) w φ V

/-- The first chord of the pass of a view. -/
abbrev chdV (Φ : Strand A) (v : View) (w : Wall) (φ : SphereMap) : DepChord := chdD Φ (resX v) (resY Φ.i v) w φ

theorem key_at (v : View) (w : Wall) (φ : SphereMap) : (chdV Φ v w φ).key Φ.J₀ = keyV Φ v := rfl

theorem pass_at (Kr : Carried Φ n B R G) (hv : v ∈ goodV Φ G) : ∃ w φ V, PassAt Φ n B R v w φ V := Kr.pass _ hv.2.2.1 hv.1

theorem kap_at (hFr : FrontStep) (S : AtBox Φ Dm) (hF : Φ.F₀.F.valid N H) (K : PassAt Φ n B R v w φ V) :
    trueK Φ R hF v = recLaw Φ.F₀.F Φ.k ((chdV Φ v w φ).zoomed Φ.J₀ (.walk Φ.s)) := by
  rw [trueK_apply, pass_front hFr S K]; rfl

theorem liv_at (hFr : FrontStep) (S : AtBox Φ Dm) (hF : Φ.F₀.F.valid N H) (hv : v ∈ goodV Φ G) (K : PassAt Φ n B R v w φ V)
    (h : trueK Φ R hF v ≠ 0) : ChdOK Φ n B (chdV Φ v w φ) := by
  refine live_ok S hv.1 K fun h0 => h ?_
  rw [kap_at hFr S hF K]; unfold recLaw
  rw [show frontLaw Φ.F₀.F Φ.k ((chdV Φ v w φ).zoomed Φ.J₀ (.walk Φ.s)) = 0 from h0, Measure.map_zero]

theorem fac_at (hFr : FrontStep) (S : AtBox Φ Dm) (hF : Φ.F₀.F.valid N H)
    (bx : Boxd Φ.J₀ Φ.s Φ.k (rdg Φ.k Φ.i Φ.s Φ.u) (n + 1) (2 + |B| + |avoid Φ.k|) N H M₀ c ν cl) (K : PassAt Φ n B R v w φ V)
    (ok : ChdOK Φ n B (chdV Φ v w φ)) : FactsAt (trueK Φ R hF) ν (keyV Φ) (Φ.F₀.F.base Φ.k) M₀ v := by
  have h1 := bx.near (chdV Φ v w φ) ok
  have h2 := bx.up (chdV Φ v w φ) ok
  have h3 := bx.adm (chdV Φ v w φ) ok
  rw [key_at] at h1 h2 h3
  refine ⟨?_, h2, h3⟩
  rw [kap_at hFr S hF K]; exact h1

theorem facs_at (hFr : FrontStep) (S : AtBox Φ Dm) (hF : Φ.F₀.F.valid N H) (Kr : Carried Φ n B R G)
    (bx : Boxd Φ.J₀ Φ.s Φ.k (rdg Φ.k Φ.i Φ.s Φ.u) (n + 1) (2 + |B| + |avoid Φ.k|) N H M₀ c ν cl) (hv : v ∈ goodV Φ G)
    (h : trueK Φ R hF v ≠ 0) : FactsAt (trueK Φ R hF) ν (keyV Φ) (Φ.F₀.F.base Φ.k) M₀ v := by
  obtain ⟨w, φ, V, K⟩ := pass_at Kr hv
  exact fac_at hFr S hF bx K (liv_at hFr S hF hv K h)

theorem low_at (hFr : FrontStep) (S : AtBox Φ Dm) (hF : Φ.F₀.F.valid N H)
    (Kr : Carried Φ n B R G) (bx : Boxd Φ.J₀ Φ.s Φ.k (rdg Φ.k Φ.i Φ.s Φ.u) (n + 1) (2 + |B| + |avoid Φ.k|) N H M₀ c ν cl) (hv : v ∈ goodV Φ G)
    (hl : resX v ∈ Φ.mids true) (hm : ∀ w φ V, PassAt Φ n B R v w φ V → (V ∩ Kb Φ).Nonempty) : FactsAt (trueK Φ R hF) ν (keyV Φ) (Φ.F₀.F.base Φ.k) M₀ v ∧
      ENNReal.ofReal c • Φ.F₀.F.base Φ.k ≤ (ν (keyV Φ v)).map Prod.fst := by
  obtain ⟨w, φ, V, K⟩ := pass_at Kr hv
  obtain ⟨k1, k2⟩ := long_ok S hl K (hm w φ V K)
  have h1 := bx.low (chdV Φ v w φ) k1 k2
  rw [key_at] at h1
  exact ⟨fac_at hFr S hF bx K k1, h1⟩

theorem near_zero {ε : ℝ} {α β : Measure BoxRecord} (h : Near ε α β) (h0 : β = 0) : α = 0 := by
  have := h.1
  rw [h0, smul_zero] at this
  exact Measure.nonpos_iff_eq_zero'.1 this

/-- **Two views which match.** -/
theorem near_at (hFr : FrontStep) (hLn : LaneStep) (S : AtBox Φ Dm) (hF : Φ.F₀.F.valid N H) (Kr : Carried Φ n B R G)
    (bx : Boxd Φ.J₀ Φ.s Φ.k (rdg Φ.k Φ.i Φ.s Φ.u) (n + 1) (2 + |B| + |avoid Φ.k|) N H M₀ c ν cl) (hv : v ∈ goodV Φ G) (hv' : v' ∈ goodV Φ G)
    {ε : ℝ} (hε : 0 < ε) {Rr : ℝ} (hR : 40 * Φ.L ≤ Rr) (hd : cl ε ≤ Rr) (hcl : Φ.p.clearEnds (Φ.h Φ.a - Rr)) (ex : resX v = resX v')
    (om : OrderedMatch (Φ.a.near (Φ.h Φ.a - Rr)) (eta Φ.i Φ.s (resY Φ.i v)) (eta Φ.i Φ.s (resY Φ.i v'))) :
    keyV Φ v' = keyV Φ v ∧ (trueK Φ R hF v ≠ 0 → trueK Φ R hF v' ≠ 0 ∧ Near ε (trueK Φ R hF v) (trueK Φ R hF v')) := by
  obtain ⟨w, φ, V, K⟩ := pass_at Kr hv
  obtain ⟨w', φ', V', K'⟩ := pass_at Kr hv'
  have kk : trueK Φ R hF v' = recLaw Φ.F₀.F Φ.k ((chdV Φ v' w' φ').zoomed Φ.J₀ (.walk Φ.s)) := kap_at hFr S hF K'
  change trueK Φ R hF v' = recLaw Φ.F₀.F Φ.k ((chdD Φ (resX v') (resY Φ.i v') w' φ').zoomed Φ.J₀ (.walk Φ.s)) at kk
  have ek : keyV Φ v' = (chdD Φ (resX v') (resY Φ.i v') w' φ').key Φ.J₀ := rfl
  change Carry Φ n B _ (resX v') _ w' φ' V' at K'
  rw [← ex] at K' kk ek
  obtain ⟨u1, u2, u3⟩ := two_ok hLn S hv.1 K K' hR hcl om
  refine ⟨ek.trans u1.symm, fun h => ?_⟩
  have ok := liv_at hFr S hF hv K h
  have nn : Near ε (trueK Φ R hF v) (trueK Φ R hF v') := by
    rw [kap_at hFr S hF K, kk]
    exact bx.close ε hε _ _ ok (u3 ok) u1 (agrees_sub (near_mono (by linarith)) u2)
  exact ⟨fun h0 => h (near_zero nn h0), nn⟩

/-- Almost every view is good, and environment and law are read back from it. -/
theorem mem_at (S : AtBox Φ Dm) (hD : 40 * Φ.L < Φ.D) (Kr : Carried Φ n B R G) (hx : x ∈ Φ.mids false) :
    ∀ᵐ y ∂Φ.pre x, Φ.view x y ∈ goodV Φ G ∧ resX (Φ.view x y) = x ∧ resY Φ.i (Φ.view x y) = y ∧ Φ.run x y = R (x, y) := by
  filter_upwards [Kr.ae x hx, pre_good S.geo x] with y h1 h2
  exact ⟨mem_goodV S.geo hD hx h2.1 h2.2 h1.1, (res_view S.geo hD hx h2.1 h2.2).1, (res_view S.geo hD hx h2.1 h2.2).2, h1.2⟩

theorem inv_le_low (hc : 0 < c) (M₀ : ℝ) : 1 / max (3 * M₀) (1 / (c * Real.exp (-M₀))) ≤ c * Real.exp (-M₀) := by
  have cpos : 0 < c * Real.exp (-M₀) := mul_pos hc (Real.exp_pos _)
  have hM : 0 < max (3 * M₀) (1 / (c * Real.exp (-M₀))) := lt_max_of_lt_right (by positivity)
  rw [div_le_iff₀ hM, ← div_le_iff₀' cpos]
  exact le_max_right _ _

/-- The data with the reference of the crossing set to zero where the record of the middle is not in `U`. -/
def cutD (Q : DepData) {U : Set Curve} (mU : MeasurableSet U) : DepData :=
  ⟨cutK Q.β (measurable_fst mU : MeasurableSet {r : Curve × Curve | r.1 ∈ U}), Q.E, Q.g, Q.T, inferInstance, inferInstance, Q.meas, Q.measT⟩

theorem cutD_in (Q : DepData) {U : Set Curve} (mU : MeasurableSet U) {r : Curve × Curve} (h : r.1 ∈ U) : (cutD Q mU).β r = Q.β r := cutK_in Q.β (measurable_fst mU) h
theorem cutD_out (Q : DepData) {U : Set Curve} (mU : MeasurableSet U) {r : Curve × Curve} (h : r.1 ∉ U) : (cutD Q mU).β r = 0 := cutK_out Q.β (measurable_fst mU) h

theorem cutD_ref (Q : DepData) {U : Set Curve} (mU : MeasurableSet U) {v : View} (h : v.1.1 ∈ U) : (cutD Q mU).ref v = Q.ref v := by
  show (cutD Q mU).β v.1 ⊗ₘ _ = _
  rw [cutD_in Q mU h]; rfl

theorem cutD_ref_out (Q : DepData) {U : Set Curve} (mU : MeasurableSet U) {v : View} (h : v.1.1 ∉ U) : (cutD Q mU).ref v = 0 := by
  show (cutD Q mU).β v.1 ⊗ₘ _ = _
  rw [cutD_out Q mU h, Measure.compProd_zero_left]

/-- **The departure at a boxed end.** -/
theorem box_found (hFr : FrontStep) (hLn : LaneStep) (S : AtBox Φ Dm)
    (hD : 40 * Φ.L < Φ.D) (Kr : Carried Φ n B R G)
    (bx : Boxd Φ.J₀ Φ.s Φ.k (rdg Φ.k Φ.i Φ.s Φ.u) (n + 1) (2 + |B| + |avoid Φ.k|) N H M₀ c ν cl) :
    ∃ Q, FoundD Q Φ (max (3 * M₀) (1 / (c * Real.exp (-M₀)))) fun ε => 40 * Φ.L + |cl ε| := by
  have L0 := S.geo.pos
  have := Kr.prob
  have : IsFiniteMeasure (Φ.F₀.F.base Φ.k) := bx.fin
  have := bx.finν
  have hF : Φ.F₀.F.valid N H := N11_3Rmu.valid_of_boxValid bx.valid
  obtain ⟨Q, hQ⟩ := push_found Φ.a (Φ.h Φ.a) (trueK Φ R hF) ν (meas_keyV Φ) (Φ.F₀.F.base Φ.k) bx.posM (meas_goodV (G := G) S.geo Kr.meas)
  obtain ⟨p, hp⟩ := kb_ne (Φ := Φ)
  obtain ⟨U, mU, hU⟩ := exists_seen S hD p hp
  -- the lane of a good view meets the box if and only if the record of the middle lies in `U`
  have seen : ∀ v ∈ goodV Φ G, ∀ w φ V, PassAt Φ n B R v w φ V → ((V ∩ Kb Φ).Nonempty ↔ v.1.1 ∈ U) := fun v hv w φ V K => by
    have e : Φ.C.middle Φ.L Φ.D false (resX v) = v.1.1 := congrArg (fun v : View => v.1.1) (view_good hv)
    rw [meets_iff S hv.1 K.lane hv.2.1 hp, hU _ hv.1, e]
  have dead : ∀ v ∈ goodV Φ G, v.1.1 ∉ U → trueK Φ R hF v = 0 := fun v hv hn => by
    by_contra h
    obtain ⟨w, φ, V, K⟩ := pass_at Kr hv
    exact hn ((seen v hv w φ V K).1 ((meets_kb S K).1 (liv_at hFr S hF hv K h).meets))
  refine ⟨cutD Q mU, ⟨fun z => (hQ.bdd z).trans (le_max_left _ _), hQ.mass, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩,
    fun ε hε Rr hRr hcl v hv v' hv' he hm => ?_⟩
  · exact (mem_at S hD Kr hx).mono fun y h => by
      show _ ∈ Q.T
      rw [hQ.set]; exact h.1
  · filter_upwards [mem_at S hD Kr hx] with y ⟨h1, h2, h3, h4⟩
    have key : Φ.law₀ x y = (trueK Φ R hF (Φ.view x y)).map (unz Φ.a (Φ.h Φ.a)) := by
      rw [trueK_apply, h2, h3, ← h4]
      exact (law_rec S.geo (box_of S) hF S.boxed x y)
    by_cases hr : (Φ.view x y).1.1 ∈ U
    · rw [cutD_ref Q mU hr, key]
      exact hQ.law _ (facs_at hFr S hF Kr bx h1)
    · rw [cutD_ref_out Q mU hr, key, dead _ h1 hr, Measure.map_zero]
      unfold weight; rw [withDensity_zero_left]
  · filter_upwards [mem_at S hD Kr (mids_sub S.geo hx)] with y ⟨h1, h2, h3, h4⟩
    by_cases hr : (Φ.view x y).1.1 ∈ U
    · rw [cutD_in Q mU hr]
      obtain ⟨k1, k2⟩ := low_at hFr S hF Kr bx h1 (by rw [h2]; exact hx) fun w φ V K => (seen _ h1 w φ V K).2 hr
      exact (hQ.low _ k1 c bx.posc k2).mono fun q hq => (inv_le_low bx.posc M₀).trans hq
    · rw [cutD_out Q mU hr]
      exact ae_zero ▸ trivial
  · change v ∈ Q.T at hv
    change v' ∈ Q.T at hv'
    rw [hQ.set] at hv hv'
    obtain ⟨r, r', hm⟩ := hm
    have e1 : v.1.1 = v'.1.1 := hm.1
    obtain ⟨ex, om⟩ := eta_match S.geo hv hv' he hm
    have a0 := abs_nonneg (cl ε)
    have hcl' : Φ.p.clearEnds (Φ.h Φ.a - Rr) := clear_mono hcl (by linarith [deep_le S.geo Φ.a])
    have hd : cl ε ≤ Rr := by linarith [le_abs_self (cl ε)]
    obtain ⟨u1, u2⟩ := near_at hFr hLn S hF Kr bx hv hv' hε (by linarith) hd hcl' ex om
    obtain ⟨-, u3⟩ := near_at hFr hLn S hF Kr bx hv' hv hε (by linarith) hd hcl' ex.symm (N11_4Rdp.match_symm om)
    obtain ⟨b1, b2, b3⟩ := hQ.near v v' u1 ⟨fun h => (u2 h).1, fun h => (u3 h).1⟩ (facs_at hFr S hF Kr bx hv) (facs_at hFr S hF Kr bx hv') ε
      fun h => (u2 h).2
    by_cases hr : v.1.1 ∈ U
    · refine ⟨?_, b2, ?_⟩
      · rw [cutD_in Q mU hr, cutD_in Q mU (e1 ▸ hr)]; exact b1
      · rw [cutD_ref Q mU hr]; exact b3
    · refine ⟨?_, b2, ?_⟩
      · rw [cutD_out Q mU hr, cutD_out Q mU (e1 ▸ hr)]
      · rw [cutD_ref_out Q mU hr]; exact ae_zero ▸ trivial

end

end IGBlueprint.Lib.N11_4Sdp
