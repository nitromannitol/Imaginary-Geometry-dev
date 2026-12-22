import IGBlueprint.Lib.N43_1FinTrk
import IGBlueprint.Lib.N43_1FinBrc
import IGBlueprint.Lib.N28_4FinFld
import IGBlueprint.Lib.N61_1U

/-!
# Node 43.1: the stopped curve of one ray as a chosen function of the field on a window

`codeO p z c W O : Fld O → Curve`. `code_sample`: for every sample of a ray, proper or plane, the
value of this function on the restricted field is almost surely the curve of the ray up to its exit
from `W` (`Reads`). `Reads.prefix`, `Reads.geometry`: monotonicity, and the comparison with the
geometries of the ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N26_1Fin
open IGBlueprint.Lib.N28_2Fin (around_maps moveField_apply measurable_moveField Fine)
open IGBlueprint.Lib.N25_6Fin (Alive posAt Walks)

/-- The stopped curve read from the field on `O`. -/
def gr (p : Seed) (V O : Window) (u : ModField O p.r) : Curve :=
  exitCurve V (rayDecode (brc p V O u))

section Code

variable {p : Seed} {V O U : Window} {m : ℂ → ℝ}

theorem measurable_gr (hp : p.good) (h0 : (0 : ℂ) ∈ points V) (hVO : insideCompactly V O)
    (hF : ∃ F, PlaneVersion p F) : Measurable (gr p V O) :=
  (measurable_exitCurve V).comp (measurable_rayDecode.comp (brc_spec hp h0 hVO hF).1)

theorem gr_of_code {e : PlaneRay} {u : ModField O p.r} (hs : e ∈ Starts) (hl : Leaves V e)
    (h : brc p V O u = rayCode (bare V e)) : gr p V O u = e.exitPath V := by
  unfold gr
  rw [h, rayDecode_rayCode (good_bare hs.1)]
  exact exitCurve_noLift hs hl

theorem gr_exit (hp : p.good) (hF : ∃ F, PlaneVersion p F) (hU : properData U m)
    (hV : exitWindow V U) (hO : exitWindow O U) (hVO : insideCompactly V O)
    (hJ : ExitPrescription p m V (exitJoint p m V U)) :
    ∀ᵐ x ∂exitJoint p m V U,
      gr p V O (reduceField p.r (restrictField O x.2)) = x.1.exitPath V := by
  filter_upwards [brc_exit hp hF hU hV hO hVO, ae_adm hJ] with x h1 h2
  exact gr_of_code (starts_of h2.good h2.tendsto) h2.leaves h1

theorem gr_ent (hp : p.good) (hF : ∃ F, PlaneVersion p F) (h0 : (0 : ℂ) ∈ points V)
    (hVO : insideCompactly V O) :
    ∀ᵐ x ∂entrance p, gr p V O (x.2.part O) = x.1.exitPath V ∧ Full x.1 := by
  have hE := entLaws_of (fun p hp => IGBlueprint.n21_2 p hp) hp
  filter_upwards [(brc_spec hp h0 hVO hF).2, hE.full] with x h1 h2
  exact ⟨gr_of_code h2.st (h2.lv V h0 hVO.1) h1, h2⟩

end Code

theorem restrict_move {U O : Window} (hO : O ≤ U) (z : ℂ) (c : ℝ) (h : Fld U) :
    restrictField (around O z) (moveField (around U z) z c h) =
      moveField (around O z) z c (restrictField O h) := by
  have hle : around O z ≤ around U z := fun w hw => mem_around.2 (hO (mem_around.1 hw))
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2.restrictField_eq hle, InteractingSLE.GFF.restrictDist_apply,
    moveField_apply around_maps, moveField_apply around_maps, N25_2.restrictField_eq hO,
    InteractingSLE.GFF.restrictDist_apply]
  congr 1
  · congr 1
    ext w
    rw [N28_2Fin.bk_apply, InteractingSLE.GFF.coe_testIncl hle, InteractingSLE.GFF.coe_testIncl hO,
      N28_2Fin.bk_apply]
  · unfold mass
    rw [InteractingSLE.GFF.coe_testIncl hle]

/-- The stopped curve from `z`, read from the field on `O`; `c` is the rotation. -/
def codeO (p : Seed) (z : ℂ) (c : ℝ) (W O : Window) (g : Fld O) : Curve :=
  (gr p (around W z) (around O z) (reduceField p.r (moveField (around O z) z c g))).map (translate z)

theorem inside_around {W O : Window} {z : ℂ} (h : insideCompactly W O) :
    insideCompactly (around W z) (around O z) := by
  have hs : closure (points (around W z)) ⊆ (fun w => w + z) ⁻¹' closure (points W) := by
    refine closure_minimal (fun w hw => subset_closure (mem_around.1 hw)) ?_
    exact isClosed_closure.preimage (continuous_id.add continuous_const)
  refine ⟨?_, fun w hw => mem_around.2 (h.2 (hs hw))⟩
  have hc : IsCompact ((fun w => w + z) ⁻¹' closure (points W)) :=
    (Homeomorph.addRight z).isCompact_preimage.2 h.1
  exact hc.of_isClosed_subset isClosed_closure hs

theorem conn_around {W : Window} {z : ℂ} (h : IsConnected (points W)) :
    IsConnected (points (around W z)) := by
  have : points (around W z) = (fun w => w + -z) '' points W := by
    ext w
    rw [mem_around]
    constructor
    · intro hw; exact ⟨w + z, hw, add_neg_cancel_right _ _⟩
    · rintro ⟨v, hv, rfl⟩; rwa [neg_add_cancel_right]
  rw [this]
  exact h.image _ (continuous_id.add continuous_const).continuousOn

theorem zero_around {W : Window} {z : ℂ} (h : z ∈ points W) : (0 : ℂ) ∈ points (around W z) :=
  mem_around.2 (by rwa [zero_add])

theorem exit_around {W O : Window} {z : ℂ} (hz : z ∈ points W) (hW : IsConnected (points W))
    (h : insideCompactly W O) : exitWindow (around W z) (around O z) :=
  ⟨zero_around hz, conn_around hW, inside_around h⟩

theorem measurable_codeO {p : Seed} (hp : p.good) (hF : ∃ F, PlaneVersion p F) {z : ℂ} {W O : Window}
    (hz : z ∈ points W) (hWO : insideCompactly W O) (c : ℝ) : Measurable (codeO p z c W O) := by
  have h1 : Measurable fun c : Curve => c.map (translate z) :=
    N61_1.measurable_cmap (N5_2.continuous_translate z)
  exact h1.comp ((measurable_gr hp (zero_around hz) (inside_around hWO) hF).comp
      ((measurable_reduceField _).comp (measurable_moveField around_maps)))

/-- `c` is the curve of the ray up to its exit from `W`. -/
def Reads (U : Window) (z : ℂ) (γ : Ray) (W : Window) (c : Curve) : Prop :=
  ∃ T ∈ Alive (around U z) γ, (∀ t < T, posAt (around U z) γ t + z ∈ points W) ∧
    posAt (around U z) γ T + z ∉ points W ∧
    ∃ h : Trk (fun t => posAt (around U z) γ t + z) z T, c = h.crv

theorem Reads.prefix {U W W' : Window} {z : ℂ} {γ : Ray} {c c' : Curve} (h : Reads U z γ W c)
    (h' : Reads U z γ W' c') (hWW : points W ⊆ points W') : c.Prefix c' := by
  obtain ⟨T, -, h1, -, h2, rfl⟩ := h
  obtain ⟨T', -, -, h3, h4, rfl⟩ := h'
  exact h4.pre (not_lt.1 fun hT => h3 (hWW (h1 T' hT)))

/-- The curve of the ray up to a time of a level. -/
theorem trk_level {V : Window} {γ : Ray} {p : Seed} (hr : Rg p V γ) (z : ℂ) {n : ℕ} {T : ℝ}
    (hT : T ≤ Ray.endTime V γ n) : ∃ h : Trk (fun t => posAt V γ t + z) z T,
      ((γ n).prefixTo T).map (translate z) = h.crv := by
  have hw := N28_2Fin.walks_of_rg hr
  have ha := hr.adm n
  have hread : ∀ t ≤ T, posAt V γ t = (γ n).η t := fun t ht => (hw.read (ht.trans hT)).2
  have h0 : Trk (fun t => (γ n).η t + z) z T :=
    ⟨(ha.continuous_η.add continuous_const).continuousOn, by simpa using ha.tendsto.add_const z⟩
  have h1 : Trk (fun t => posAt V γ t + z) z T := by
    refine ⟨h0.cont.congr fun t ht => ?_, h0.bot.congr' ?_⟩
    · show posAt V γ t + z = _; rw [hread t ht]
    · filter_upwards [eventually_le_atBot T] with t ht
      show _ = posAt V γ t + z; rw [hread t ht]
  refine ⟨h1, ?_⟩
  have hg : (γ n).geometricTo T := ha.geometricTo_le hT
  have h2 := N30_1RayPrefix.prefixTo_map_eq_raw hg z
  dsimp only at h2
  rw [h2]
  show Curve.ofRaw h0.raw = Curve.ofRaw h1.raw
  rw [h0.raw_congr h1 fun t ht => by show _ = posAt V γ t + z; rw [hread t ht]]

theorem Reads.geometry {U W : Window} {z : ℂ} {γ : Ray} {c : Curve} {p : Seed}
    (hr : Rg p (around U z) γ) (h : Reads U z γ W c) : ∃ n, c.Prefix (Ray.geometry U z γ n) := by
  obtain ⟨T, ⟨n, hn⟩, -, -, h2, rfl⟩ := h
  obtain ⟨h3, h4⟩ := trk_level hr z (n := n) le_rfl
  refine ⟨n, ?_⟩
  show Curve.Prefix _ (((γ n).prefixTo (Ray.endTime (around U z) γ n)).map (translate z))
  rw [h4]
  exact h3.pre hn

/-- The stopped ray, moved to its seed. -/
theorem reads_stop {U W : Window} {z : ℂ} {γ : Ray} {p : Seed} (hr : Rg p (around U z) γ)
    (hz : z ∈ points W) (hW : insideCompactly W U) :
    Reads U z γ W (((Ray.stop (around U z) (around W z) γ).exitPath (around W z)).map (translate z)) := by
  have h0 := zero_around hz
  have hWi := inside_around (z := z) hW
  obtain ⟨n, hn⟩ := exists_level hr.ex hWi
  have hn' := subset_closure.trans hn
  have ha := hr.adm n
  have hw := N28_2Fin.walks_of_rg hr
  rw [hr.stop_eq h0 hWi hn']
  set T := (γ n).exitTime (around W z) with hTd
  have hT : T ≤ Ray.endTime (around U z) γ n := ha.le_exit h0 hn'
  have hl := ha.leaves_sub h0 hn'
  have e1 : ((γ n).exitRay (around W z)).exitTime (around W z) = T := ha.exitTime_restrict h0 hn'
  have e2 : ((γ n).exitRay (around W z)).exitPath (around W z) = (γ n).prefixTo T := by
    have := exitPath_congr (V := around W z) (a := (γ n).exitRay (around W z)) (b := γ n) (e1.trans rfl)
      (fun t ht => ((SamePast.absolute (γ n) T).η (mem_Iic.2 (e1 ▸ ht))).symm)
    exact this
  obtain ⟨h3, h4⟩ := trk_level hr z hT
  refine ⟨T, ⟨n, hT⟩, fun t ht => ?_, ?_, h3, by rw [e2, h4]⟩
  · rw [(hw.read (ht.le.trans hT)).2]; exact mem_around.1 (hl.2 t ht)
  · rw [(hw.read hT).2]; exact fun h => hl.1 (mem_around.2 h)

section Sample

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- Regularity of one sample. -/
theorem ae_rg_one {b : Background} {p : Seed} (hp : p.good) (hb : b.fits p) {z : ℂ} {θ : ℝ}
    {h : Ω → Fld b.U} {γ : Ω → Ray} (hs : RaySample b p P z θ h γ) :
    ∀ᵐ x ∂P, Rg p (around b.U z) (γ x) := by
  obtain ⟨hz, -, hs⟩ := hs
  rcases bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, rfl⟩
  · have hs' := (ite_eq_right hU ▸ hs : HasLawOn P _ _)
    exact rg_proper (exitLaws_of N22_1Fin.n22_1_of hp
      (N30_2Around.properData_around _ h1 hU h3 h2 hz)) hs'
  · obtain ⟨e, he, hal⟩ := (ite_eq_left hU ▸ hs : ∃ e : Ω → PlaneRay, _)
    have hE := entLaws_of (fun p hp => IGBlueprint.n21_2 p hp) hp
    have hfull := hE.full
    rw [← he.2] at hfull
    filter_upwards [hal, ae_of_ae_map he.1 hfull] with x ⟨j, _, hj⟩ hx
    rw [hj, around_top hU]
    exact rg_plane hx j

/-- **Every sample is read from the field by the same function.** -/
theorem code_sample {b : Background} {p : Seed} (hp : p.good) (hF : ∃ F, PlaneVersion p F)
    (hb : b.fits p) {z : ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} (hs : RaySample b p P z θ h γ)
    {W O : Window} (hz : z ∈ points W) (hWc : IsConnected (points W)) (hOc : IsConnected (points O))
    (hWO : insideCompactly W O) (hOU : insideCompactly O b.U) :
    ∀ᵐ x ∂P, Reads b.U z (γ x) W (codeO p z (θ * p.σ) W O (restrictField O (h x))) := by
  have hWU : insideCompactly W b.U := ⟨hWO.1, hWO.2.trans (subset_closure.trans hOU.2)⟩
  have hOU' : O ≤ b.U := fun w hw => hOU.2 (subset_closure hw)
  have hrg := ae_rg_one hp hb hs
  suffices h1 : ∀ᵐ x ∂P, codeO p z (θ * p.σ) W O (restrictField O (h x)) =
      ((Ray.stop (around b.U z) (around W z) (γ x)).exitPath (around W z)).map (translate z) by
    filter_upwards [h1, hrg] with x h2 h3
    rw [h2]; exact reads_stop h3 hz hWU
  obtain ⟨hzU, -, hs⟩ := hs
  rcases bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, rfl⟩
  · have hs' : HasLawOn P (fun x => (γ x, moveField (around U z) z (θ * p.σ) (h x)))
        (maximal p (around U z) fun w => m (w + z) + θ * p.σ) := by
      have hs' := (ite_eq_right hU ▸ hs : HasLawOn P _ _)
      exact hs'
    have hV := N30_2Around.properData_around (θ * p.σ) h1 hU h3 h2 hzU
    have hE := exitLaws_of N22_1Fin.n22_1_of hp hV
    have hWe : exitWindow (around W z) (around U z) := exit_around hz hWc hWU
    have hOe : exitWindow (around O z) (around U z) :=
      exit_around (hWO.2 (subset_closure hz)) hOc hOU
    have hl := law_stop hE hs' hWe
    have h4 := gr_exit hp hF hV hWe hOe (inside_around hWO) (hE.pres _ hWe)
    rw [← hl.2] at h4
    filter_upwards [ae_of_ae_map hl.1 h4] with x hx
    unfold codeO
    congr 1
    rw [← restrict_move hOU']
    exact hx
  · obtain ⟨e, he, hal⟩ := (ite_eq_left hU ▸ hs : ∃ e : Ω → PlaneRay, _)
    have hr := N21_2.seed_r_pos hp
    have h4 := gr_ent hp hF (zero_around hz) (inside_around (z := z) hWO)
    rw [← he.2] at h4
    filter_upwards [hal, ae_of_ae_map he.1 h4] with x ⟨j, _, hj⟩ ⟨hx, hfull⟩
    have h0 := zero_around (W := W) hz
    have hc := (inside_around (z := z) hWO).1
    have e1 := stop_plane hfull j 0 h0 hc
    rw [addIndex_zero', add_zero] at e1
    have hT : (((e x).addIndex j).absolute ((e x).exitTime (around W z))).exitTime (around W z) =
        (e x).exitTime (around W z) :=
      exitTime_congr (a := (e x).addIndex j) (SamePast.absolute ((e x).addIndex j) _) (hfull.lv _ h0 hc) le_rfl
    have e2 : (Ray.stop (around (Background.plane p.r).U z) (around W z) (γ x)).exitPath (around W z) =
        (e x).exitPath (around W z) := by
      rw [hj, around_top hU, e1]
      exact exitPath_congr hT fun t ht =>
        ((SamePast.absolute ((e x).addIndex j) _).η (mem_Iic.2 (hT ▸ ht))).symm
    rw [e2, ← hx]
    unfold codeO
    congr 2
    have h5 := N28_4Fin.part_nf hr z (θ * p.σ) (h x) (around O z)
    have h6 := restrict_move (U := ⊤) (O := O) le_top z (θ * p.σ) (h x)
    rw [around_top rfl] at h6
    exact (congrArg (reduceField p.r) h6.symm).trans h5.symm

end Sample

end IGBlueprint.Lib.N43_1Fin
