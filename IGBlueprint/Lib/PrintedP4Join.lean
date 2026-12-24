import IGBlueprint.Lib.N29_12Fin
import IGBlueprint.Arrivals
import IGBlueprint.Boundary
import IGBlueprint.Capacity
import IGBlueprint.GateLines
import IGBlueprint.Lib.N22_1Local
import IGBlueprint.Lib.N27_3ShoreDefs
import IGBlueprint.Lib.N27_4FinClock
import IGBlueprint.Lib.N43_1Fin
import IGBlueprint.Lib.N58_1FinAsm
import IGBlueprint.Lib.N5_2FinD
import IGBlueprint.Lib.N5_2FinU
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N34_3_Pockets
import IGBlueprint.HalfRays
import IGBlueprint.S27Arrival
import IGBlueprint.S28Graph

/-!
# Flow lines of one angle do not separate after a shared stretch

For a ray and a boundary line (`ray_line_no_separate`) the line is compared with the dense rays
which join it (`CoverShared`, a premise), and the two interior rays are compared by
`rays_no_separate`.

The domain is the half-plane with step boundary data.  The lines are read in one plane field which agrees
with the field of the half-plane near them: the path of a ray up to its exit from a window is a function of
the field near the window (`plane_fun`, `dom_read`).  In the plane field the contact rule forces forward
following at every contact with a common incoming arc, and `follow` then runs along the whole ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin

/-- The stopped path of the plane ray is a function of the field near the window. -/
private theorem plane_fun {k : ℝ} (hk : flowing k) (hG : IGBlueprint.PlaneGraph (sd k)) (a o : Finset (ℕ × ℕ))
    (hP : Pr (cw a) (cw o)) :
    ∃ g : ModField (cw o) (sd k).r → Curve, Measurable g ∧
      ∀ᵐ y ∂entrance (sd k), y.1.exitPath (cw a) = g (y.2.part (cw o)) := by
  obtain ⟨-, g, hg, h⟩ := IGBlueprint.Lib.N22_1Local.planeLocal_of_inside (p := sd k) (V := cw a)
    (O := cw o) (good hk) hP.1 hP.2.2.2.1 hG
  exact ⟨g, hg, h.mono fun y hy => hy.symm⟩

/-- **The stopped ray of the half-plane field is that function of its field near the window.** -/
private theorem dom_read {k : ℝ} (hk : flowing k) {F : WPField (sd k).r → PlaneRay}
    (hF : PlaneVersion (sd k) F) {U : Window} {m : ℂ → ℝ} (hU : properData U m)
    {a o : Finset (ℕ × ℕ)} (hP : Pr (cw a) (cw o)) (hO : insideCompactly (cw o) U)
    {g : ModField (cw o) (sd k).r → Curve}
    (hg : ∀ᵐ y ∂entrance (sd k), y.1.exitPath (cw a) = g (y.2.part (cw o)))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {γ : Ω → Ray}
    {X : Ω → Fld U} (hlaw : HasLawOn P (fun x => (γ x, X x)) (IGBlueprint.maximal (sd k) U m)) :
    ∀ᵐ x ∂P, (Ray.stop U (cw a) (γ x)).exitPath (cw a) =
      g (reduceField (sd k).r (restrictField (cw o) (X x))) := by
  have hp : (sd k).good := good hk
  have hr := IGBlueprint.Lib.N21_2.seed_r_pos hp
  have E := IGBlueprint.Lib.N25_1Fin.exitLaws_of IGBlueprint.Lib.N22_1Fin.n22_1_of hp hU
  have hW : exitWindow (cw a) U :=
    ⟨hP.1, hP.2.1, hP.2.2.2.1.1, hP.2.2.2.1.2.trans (subset_closure.trans hO.2)⟩
  have hl := IGBlueprint.Lib.N25_1Fin.law_stop E hlaw hW
  have hc : ∀ᵐ H ∂plaw (sd k), (con F 0 H).exitPath (cw a) =
      g ((nf (sd k).r 0 (0 * (sd k).σ) H).part (cw o)) :=
    ae_read hp hF 0 _ (Q := fun y => y.1.exitPath (cw a) = g (y.2.part (cw o))) hg
  have h1 := exit_carry hp (show (sd k).q < 4 from hk.2) hF hU hP hO 0 hc
  rw [← hl.2] at h1
  filter_upwards [ae_of_ae_map hl.1 h1] with x ⟨H, c, hf, he⟩
  rw [he, c, part_nf hr]
  exact congrArg g (Quot.sound (IGBlueprint.Lib.N29_12Fin.fc_symm hf))

/-- What is used of one ray of the half-plane field `f`. -/
private structure Src (k θ : ℝ) (g : ∀ _ o : Finset (ℕ × ℕ), ModField (cw o) (sd k).r → Curve)
    (f : HField) (z : ℂ) (γ : Ray) : Prop where
  zH : z ∈ points hWin
  rg : IGBlueprint.Lib.N25_1Fin.Rg (sd k) (around hWin z) γ
  fine : Fine (around hWin z) γ
  read : ∀ a o, Pr (cw a) (cw o) → insideCompactly (cw o) (around hWin z) →
    (Ray.stop (around hWin z) (cw a) γ).exitPath (cw a) =
      g a o (reduceField (sd k).r (restrictField (cw o)
        (moveField (around hWin z) z (θ * (sd k).σ) f)))

/-- What is used of the plane field `H` at the source `z`. -/
private structure Pl (k θ : ℝ) (F : WPField (sd k).r → PlaneRay)
    (g : ∀ _ o : Finset (ℕ × ℕ), ModField (cw o) (sd k).r → Curve)
    (H : PlaneField) (z : ℂ) : Prop where
  nice : Nice (ray F θ z H)
  read : ∀ a o, Pr (cw a) (cw o) →
    (ray F θ z H).exitPath (cw a) = g a o ((nf (sd k).r z (θ * (sd k).σ) H).part (cw o))

private theorem mem_V {z u : ℂ} : u ∈ points (around hWin z) ↔ u + z ∈ points hWin :=
  IGBlueprint.Lib.N25_1Fin.mem_around

variable {k θ : ℝ} {g : ∀ _ o : Finset (ℕ × ℕ), ModField (cw o) (sd k).r → Curve}
  {F : WPField (sd k).r → PlaneRay} {f : HField} {z w : ℂ} {γ δ : Ray} {Y : PlaneField}

/-- Windows about a compact set which holds the past of the ray up to a live time. -/
private theorem win (h : Src k θ g f z γ) {K : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K)
    (hKV : K ⊆ points (around hWin z)) (h0 : (0 : ℂ) ∈ K) {v : ℝ}
    (hv : v ∈ IGBlueprint.Lib.N25_6Fin.Alive (around hWin z) γ)
    (htr : ∀ q ≤ v, IGBlueprint.Lib.N25_6Fin.posAt (around hWin z) γ q ∈ K) :
    ∃ a o, Pr (cw a) (cw o) ∧ insideCompactly (cw o) (around hWin z) ∧ K ⊆ points (cw a) ∧
      ∃ T, v < T ∧ T ∈ IGBlueprint.Lib.N25_6Fin.Alive (around hWin z) γ ∧
        Stp (Ray.stop (around hWin z) (cw a) γ) T
          ((Ray.stop (around hWin z) (cw a) γ).exitPath (cw a)) ∧
        ∀ q ≤ T, (Ray.stop (around hWin z) (cw a) γ).η q =
          IGBlueprint.Lib.N25_6Fin.posAt (around hWin z) γ q := by
  set V := around hWin z with hV
  obtain ⟨a, ha1, ha2, ha3⟩ := exists_cw hK hKc V.isOpen hKV
  obtain ⟨b, hb1, hb2, hb3⟩ := exists_cw (compact_cw a) ha2.closure V.isOpen ha3
  have h0a : (0 : ℂ) ∈ points (cw a) := ha1 h0
  have hPr : Pr (cw a) (cw b) := ⟨h0a, ha2, hb2, ⟨compact_cw a, hb1⟩, compact_cw b⟩
  have haV : insideCompactly (cw a) V := ⟨compact_cw a, ha3⟩
  refine ⟨a, b, hPr, ⟨compact_cw b, hb3⟩, ha1, ?_⟩
  obtain ⟨n, hvn, -, hpos⟩ := h.fine.at_live hv
  obtain ⟨N, hN⟩ := IGBlueprint.Lib.N25_1Fin.exists_level h.rg.ex haV
  have hadm := h.rg.adm_stop h0a haV
  set e1 := Ray.stop V (cw a) γ with he1
  have hstop : e1 = (γ N).exitRay (cw a) := h.rg.stop_eq h0a haV (subset_closure.trans hN)
  have hNl := (h.rg.adm N).leaves
  have hNout : (γ N).η ((γ N).exitTime (exhauster V N)) ∉ points (cw a) :=
    fun h1 => hNl.1 (hN (subset_closure h1))
  have hNW : IGBlueprint.Lib.N22_1Fin.Leaves (cw a) (γ N) :=
    IGBlueprint.Lib.N22_1Fin.leaves_of h0a (h.rg.adm N).tendsto (h.rg.adm N).continuous_η ⟨_, hNout⟩
  set T := (γ N).exitTime (cw a) with hT
  have hTe : T ≤ Ray.endTime V γ N := IGBlueprint.Lib.N22_1Fin.exitTime_le h0a (h.rg.adm N).tendsto hNout
  have hT1 : e1.exitTime (cw a) = T := by
    rw [hstop]
    exact IGBlueprint.Lib.N22_1Fin.exitTime_congr (IGBlueprint.Lib.N22_1Fin.SamePast.absolute (γ N) _) hNW le_rfl
  have heη : ∀ q ≤ T, e1.η q = IGBlueprint.Lib.N25_6Fin.posAt V γ q := fun q hq => by
    rw [(h.fine.walks.read (hq.trans hTe)).2, hstop]
    show (γ N).η (min T q) = _
    rw [min_eq_right hq]
  have hvT : v < T := by
    by_contra hcon
    have h1 : IGBlueprint.Lib.N25_6Fin.posAt V γ T ∈ points (cw a) := ha1 (htr T (not_lt.1 hcon))
    rw [(h.fine.walks.read hTe).2] at h1
    exact hNW.1 h1
  refine ⟨T, hvT, ⟨N, hTe⟩, ⟨?_, fun q hq => ?_, ?_⟩, heη⟩
  · have := hadm.geometricTo_le le_rfl
    rwa [hT1] at this
  · have h1 := locArc_of ((h.fine.isPath (p := sd k) (θ := θ) (j := 0)).arc q
      (show q ∈ IGBlueprint.Lib.N25_6Fin.Alive V γ from ⟨N, hq.le.trans hTe⟩))
    refine LocArc.shiftBy h1 (-z) ?_
    filter_upwards [Iio_mem_nhds hq] with q' hq'
    rw [heη q' (le_of_lt hq'), h.fine.pos_eq ⟨N, (le_of_lt hq').trans hTe⟩, add_neg_cancel_right]
  · show e1.prefixTo T = e1.prefixTo (e1.exitTime (cw a))
    rw [hT1]

/-- The ray of the half-plane field and the plane ray have the same stopped path, and so their times
match.  The last clause says that a plane ray which stays near `K` has not yet left the window. -/
private theorem times (h : Src k θ g f z γ) (hk : flowing k) (hpl : Pl k θ F g Y z) {a o c : Finset (ℕ × ℕ)}
    (hPr : Pr (cw a) (cw o)) (ho : insideCompactly (cw o) (around hWin z))
    (hc : closure (points (cw c)) ⊆ points hWin) (hoc : ∀ u ∈ points (cw o), u + z ∈ points (cw c))
    (hf : fieldCongr (sd k).r (restrictField (cw c) f) (restrictField (cw c) Y)) {T : ℝ}
    (hTa : T ∈ IGBlueprint.Lib.N25_6Fin.Alive (around hWin z) γ)
    (hst : Stp (Ray.stop (around hWin z) (cw a) γ) T
      ((Ray.stop (around hWin z) (cw a) γ).exitPath (cw a)))
    (hη : ∀ q ≤ T, (Ray.stop (around hWin z) (cw a) γ).η q =
      IGBlueprint.Lib.N25_6Fin.posAt (around hWin z) γ q) :
    ∃ T1 : ℝ, ∃ ε δ' : ℝ → ℝ, Continuous ε ∧ Continuous δ' ∧ Monotone ε ∧ Monotone δ' ∧
      StrictMonoOn ε (Iic T) ∧ StrictMonoOn δ' (Iic T1) ∧
      (∀ r ≤ T, ε r ≤ T1 ∧ δ' (ε r) = r ∧ ln F θ z Y (ε r) = (Passage.ray hWin z γ k θ).pos r) ∧
      (∀ q ≤ T1, δ' q ≤ T ∧ ε (δ' q) = q ∧ (Passage.ray hWin z γ k θ).pos (δ' q) = ln F θ z Y q) ∧
      (∀ q, (∀ q' ≤ q, ln F θ z Y q' - z ∈ points (cw a)) → q < T1) := by
  have hp : (sd k).good := good hk
  have hr := IGBlueprint.Lib.N21_2.seed_r_pos hp
  set V := around hWin z with hV
  set e := Ray.stop V (cw a) γ with he
  set e' := ray F θ z Y with he'
  have hfield : reduceField (sd k).r (restrictField (cw o) (moveField V z (θ * (sd k).σ) f)) =
      (nf (sd k).r z (θ * (sd k).σ) Y).part (cw o) := by
    have h1 := move_restrict (U := ⊤) (V := ⊤) (O := cw c) (W := cw o) (z := z)
      (c := θ * (sd k).σ) le_top le_top (fun _ _ => trivial) hoc Y
    have h2 := move_restrict (U := hWin) (V := V) (O := cw c) (W := cw o) (z := z)
      (c := θ * (sd k).σ) (subset_closure.trans hc) (subset_closure.trans ho.2)
      (fun _ hu => mem_V.1 hu) hoc f
    rw [part_nf hr, ← h1, ← h2]
    exact IGBlueprint.Lib.N29_12Fin.fc_move hoc hf
  have st' := stp_of_nice hpl.nice (cw a)
  have hpath : e.exitPath (cw a) = e'.exitPath (cw a) := by
    rw [he, h.read a o hPr ho, he', hpl.read a o hPr]
    exact congrArg (g a o) hfield
  set T1 := e'.exitTime (cw a) with hT1
  obtain ⟨g0, hg0⟩ := iso_of_prefix hst.geo st'.geo hst.arc st'.arc
    (hst.pre.trans (hpath.trans st'.pre.symm))
  set ε : ℝ → ℝ := fun r => (g0 ⟨min r T, show min r T ≤ T from min_le_right _ _⟩ : ℝ) with hε
  set δ' : ℝ → ℝ := fun q => (g0.symm ⟨min q T1, show min q T1 ≤ T1 from min_le_right _ _⟩ : ℝ) with hδ
  have hεval : ∀ r (hrT : r ≤ T), ε r = (g0 ⟨r, hrT⟩ : ℝ) := fun r hrT =>
    congrArg (fun x : Iic T => ((g0 x : Iic T1) : ℝ)) (Subtype.ext (min_eq_left hrT))
  have hδval : ∀ q (hqT : q ≤ T1), δ' q = (g0.symm ⟨q, hqT⟩ : ℝ) := fun q hqT =>
    congrArg (fun x : Iic T1 => ((g0.symm x : Iic T) : ℝ)) (Subtype.ext (min_eq_left hqT))
  have hεT : ∀ r ≤ T, ε r ≤ T1 := fun r hrT => by rw [hεval r hrT]; exact (g0 _).2
  have hδT : ∀ q ≤ T1, δ' q ≤ T := fun q hqT => by rw [hδval q hqT]; exact (g0.symm _).2
  have hδε : ∀ r ≤ T, δ' (ε r) = r := fun r hrT => by
    rw [hδval _ (hεT r hrT)]
    have : (⟨ε r, hεT r hrT⟩ : Iic T1) = g0 ⟨r, hrT⟩ := Subtype.ext (hεval r hrT)
    rw [this, g0.symm_apply_apply]
  have hεδ : ∀ q ≤ T1, ε (δ' q) = q := fun q hqT => by
    rw [hεval _ (hδT q hqT)]
    have : (⟨δ' q, hδT q hqT⟩ : Iic T) = g0.symm ⟨q, hqT⟩ := Subtype.ext (hδval q hqT)
    rw [this, g0.apply_symm_apply]
  have hpos : ∀ r ≤ T, ln F θ z Y (ε r) = (Passage.ray hWin z γ k θ).pos r := fun r hrT => by
    have hal : r ∈ IGBlueprint.Lib.N25_6Fin.Alive V γ := low_alive hTa hrT
    have h1 : e'.η (ε r) = e.η r := by rw [hεval r hrT]; exact hg0 ⟨r, hrT⟩
    show e'.η (ε r) + z = _
    rw [h1, hη r hrT]
    exact (h.fine.pos_eq hal).symm
  refine ⟨T1, ε, δ', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_subtype_val.comp (g0.continuous.comp
      (Continuous.subtype_mk (continuous_id.min continuous_const) _))
  · exact continuous_subtype_val.comp (g0.symm.continuous.comp
      (Continuous.subtype_mk (continuous_id.min continuous_const) _))
  · exact fun x y hxy => g0.monotone (show min x T ≤ min y T from min_le_min_right T hxy)
  · exact fun x y hxy => g0.symm.monotone (show min x T1 ≤ min y T1 from min_le_min_right T1 hxy)
  · intro x hx y hy hxy
    rw [hεval x hx, hεval y hy]
    exact g0.strictMono (show (⟨x, hx⟩ : Iic T) < ⟨y, hy⟩ from hxy)
  · intro x hx y hy hxy
    rw [hδval x hx, hδval y hy]
    exact g0.symm.strictMono (show (⟨x, hx⟩ : Iic T1) < ⟨y, hy⟩ from hxy)
  · exact fun r hrT => ⟨hεT r hrT, hδε r hrT, hpos r hrT⟩
  · intro q hqT
    refine ⟨hδT q hqT, hεδ q hqT, ?_⟩
    rw [← hpos _ (hδT q hqT), hεδ q hqT]
  · intro q hq
    by_contra hcon
    have h1 : ln F θ z Y T1 - z ∈ points (cw a) := hq T1 (not_lt.1 hcon)
    have h2 : ln F θ z Y T1 - z = e'.η T1 := add_sub_cancel_right _ _
    rw [h2] at h1
    have hb : Bornology.IsBounded (points (cw a)) := (compact_cw a).isBounded.subset subset_closure
    obtain ⟨u, hu⟩ := (hpl.nice.top.eventually (Bornology.isBounded_def.1 hb)).exists
    exact (IGBlueprint.Lib.N22_1Fin.leaves_of hPr.1
      (IGBlueprint.Lib.N22_1Fin.Starts.tendsto hpl.nice.full.st) hpl.nice.cont ⟨u, hu⟩).1 h1

/-- The past of a ray up to a live time, with its start: compact, connected and in the domain. -/
private theorem past (h : Src k θ g f z γ) {v : ℝ} (hv : v ∈ IGBlueprint.Lib.N25_6Fin.Alive (around hWin z) γ) :
    let K := insert (0 : ℂ) (IGBlueprint.Lib.N25_6Fin.posAt (around hWin z) γ '' Iic v)
    IsCompact K ∧ IsConnected K ∧ K ⊆ points (around hWin z) := by
  intro K
  obtain ⟨n, -, -, hpos⟩ := h.fine.at_live hv
  have hK : K = (γ n).trace v :=
    congrArg (insert (0 : ℂ)) (image_congr fun q (hq : q ≤ v) => hpos q hq)
  have hadm := h.rg.adm n
  refine ⟨hK ▸ hadm.compact_trace v, hK ▸ connected_trace hadm.tendsto hadm.continuous_η v, ?_⟩
  rintro u (rfl | ⟨q, hq, rfl⟩)
  · exact mem_V.2 (by simpa using h.zH)
  · exact h.fine.walks.pos_mem (low_alive hv hq)

private theorem arcA (h : Src k θ g f z γ) {r : ℝ}
    (hr : r ∈ IGBlueprint.Lib.N25_6Fin.Alive (around hWin z) γ) :
    LocArc (Passage.ray hWin z γ k θ).pos r :=
  locArc_of ((h.fine.isPath (p := sd k) (θ := θ) (j := 0)).arc r hr)

/-- **One direction.**  The second line follows the first as far as the first is defined. -/
private theorem go (hk : flowing k) (hs : Src k θ g f z γ) (ht : Src k θ g f w δ)
    (hY : ∀ c, (points (cw c)).Nonempty → insideCompactly (cw c) hWin →
      ∃ Y, Pl k θ F g Y z ∧ Pl k θ F g Y w ∧
        (∀ s t, ln F θ z Y s = ln F θ w Y t → CR (ln F θ z Y) (ln F θ w Y) s t) ∧
        fieldCongr (sd k).r (restrictField (cw c) f) (restrictField (cw c) Y))
    {s₀ s₁ t₀ t₁ S : ℝ} (h01 : s₀ < s₁) (h01' : t₀ < t₁)
    (hs1 : s₁ ∈ (Passage.ray hWin z γ k θ).I) (ht1 : t₁ ∈ (Passage.ray hWin w δ k θ).I)
    (heq : (Passage.ray hWin z γ k θ).piece s₀ s₁ = (Passage.ray hWin w δ k θ).piece t₀ t₁)
    (hS : S ∈ (Passage.ray hWin z γ k θ).I) (hlt : s₁ < S) :
    ∃ T ∈ (Passage.ray hWin w δ k θ).I, t₁ < T ∧
      (Passage.ray hWin z γ k θ).piece s₀ S = (Passage.ray hWin w δ k θ).piece t₀ T := by
  change s₁ ∈ IGBlueprint.Lib.N25_6Fin.Alive (around hWin z) γ at hs1
  change S ∈ IGBlueprint.Lib.N25_6Fin.Alive (around hWin z) γ at hS
  change t₁ ∈ IGBlueprint.Lib.N25_6Fin.Alive (around hWin w) δ at ht1
  set A := Passage.ray hWin z γ k θ with hA
  set C := Passage.ray hWin w δ k θ with hC
  set pz := IGBlueprint.Lib.N25_6Fin.posAt (around hWin z) γ with hpz
  set pw := IGBlueprint.Lib.N25_6Fin.posAt (around hWin w) δ with hpw
  have hAp : ∀ r ∈ IGBlueprint.Lib.N25_6Fin.Alive (around hWin z) γ, A.pos r = pz r + z :=
    fun r hr => hs.fine.pos_eq hr
  have hCp : ∀ r ∈ IGBlueprint.Lib.N25_6Fin.Alive (around hWin w) δ, C.pos r = pw r + w :=
    fun r hr => ht.fine.pos_eq hr
  have contA : ∀ u ∈ IGBlueprint.Lib.N25_6Fin.Alive (around hWin z) γ, ∀ l,
      ContinuousOn A.pos (Icc l u) := fun u hu l r hr =>
    (arcA hs (low_alive hu hr.2)).contAt.continuousWithinAt
  have contC : ∀ u ∈ IGBlueprint.Lib.N25_6Fin.Alive (around hWin w) δ, ∀ l,
      ContinuousOn C.pos (Icc l u) := fun u hu l r hr =>
    (arcA ht (low_alive hu hr.2)).contAt.continuousWithinAt
  obtain ⟨ς, ς0, ς1, hς⟩ := fol_of_arcs (α := A.pos) (β := C.pos) h01 h01' (contA s₁ hs1 s₀)
    (fun q hq => arcA hs (low_alive hs1 hq.2.le)) (contC t₁ ht1 t₀)
    (fun q hq => arcA ht (low_alive ht1 hq.2.le)) heq
  have hmeet : C.pos t₁ = A.pos s₁ := by rw [← ς1]; exact hς.pos s₁ (right_mem_Icc.2 h01.le)
  -- the two compact sets
  obtain ⟨Kz1, Kz2, Kz3⟩ := past hs hS
  obtain ⟨Kw1, Kw2, Kw3⟩ := past ht ht1
  set Kz := insert (0 : ℂ) (pz '' Iic S) with hKz
  set Kw0 := insert (0 : ℂ) (pw '' Iic t₁) with hKw0
  set Kw := Kw0 ∪ (fun u => u + (z - w)) '' Kz with hKw
  have hKzp : ∀ q ≤ S, pz q ∈ Kz := fun q hq => mem_insert_of_mem _ ⟨q, hq, rfl⟩
  have hmeet' : pw t₁ = pz s₁ + (z - w) := by
    have h1 := hCp t₁ ht1
    rw [hmeet, hAp s₁ hs1] at h1
    linear_combination -h1
  have hKwc : IsCompact Kw := Kw1.union (Kz1.image (continuous_id.add continuous_const))
  have hKwn : IsConnected Kw :=
    IsConnected.union ⟨pw t₁, mem_insert_of_mem _ ⟨t₁, self_mem_Iic, rfl⟩,
      ⟨pz s₁, hKzp s₁ hlt.le, hmeet'.symm⟩⟩ Kw2 (Kz2.image _ (by fun_prop))
  have hKwV : Kw ⊆ points (around hWin w) := by
    rintro u (hu | ⟨v, hv, rfl⟩)
    · exact Kw3 hu
    · refine mem_V.2 ?_
      rw [show v + (z - w) + w = v + z by ring]
      exact mem_V.1 (Kz3 hv)
  obtain ⟨a, o, hP, ho, hKa, T, hST, hTa, hst, hη⟩ :=
    win hs Kz1 Kz2 Kz3 (mem_insert _ _) hS (fun q hq => hKzp q hq)
  obtain ⟨a', o', hP', ho', hKa', T', hT', hTa', hst', hη'⟩ :=
    win ht hKwc hKwn hKwV (Or.inl (mem_insert _ _)) ht1
      (fun q hq => Or.inl (mem_insert_of_mem _ ⟨q, hq, rfl⟩))
  -- one window about everything which is read
  have hz1 : pz s₁ ∈ points (cw o) :=
    hP.2.2.2.1.2 (subset_closure (hKa (hKzp s₁ hlt.le)))
  have hw1 : pw t₁ ∈ points (cw o') :=
    hP'.2.2.2.1.2 (subset_closure (hKa' (Or.inl (mem_insert_of_mem _ ⟨t₁, self_mem_Iic, rfl⟩))))
  set L := (fun u => u + z) '' closure (points (cw o)) ∪
    (fun u => u + w) '' closure (points (cw o')) with hL
  have hLc : IsCompact L :=
    ((compact_cw o).image (continuous_id.add continuous_const)).union
      ((compact_cw o').image (continuous_id.add continuous_const))
  have hLn : IsConnected L := by
    refine IsConnected.union ⟨pz s₁ + z, ⟨pz s₁, subset_closure hz1, rfl⟩,
      ⟨pw t₁, subset_closure hw1, ?_⟩⟩
      (hP.2.2.1.closure.image _ (by fun_prop)) (hP'.2.2.1.closure.image _ (by fun_prop))
    show pw t₁ + w = pz s₁ + z
    rw [hmeet']; ring
  have hLH : L ⊆ points hWin := by
    rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact mem_V.1 (ho.2 hu)
    · exact mem_V.1 (ho'.2 hu)
  obtain ⟨c, hcL, -, hcH⟩ := exists_cw hLc hLn (hWin : Window).isOpen hLH
  obtain ⟨Y, hz, hw, hCR, hf⟩ := hY c (hLn.nonempty.mono hcL) ⟨compact_cw c, hcH⟩
  obtain ⟨T1, ε, dz, εc, dzc, εm, -, εs, dzs, hε, hdz, -⟩ :=
    times hs hk hz hP ho hcH (fun u hu => hcL (Or.inl ⟨u, subset_closure hu, rfl⟩)) hf hTa hst hη
  obtain ⟨T1', ε', dw, ε'c, dwc, -, dwm, ε's, dws, hε', hdw, hexit⟩ :=
    times ht hk hw hP' ho' hcH (fun u hu => hcL (Or.inr ⟨u, subset_closure hu, rfl⟩)) hf hTa'
      hst' hη'
  set X := ln F θ z Y with hX
  set Z := ln F θ w Y with hZ
  have hs1T : s₁ ≤ T := (hlt.trans hST).le
  have hs0T : s₀ ≤ T := h01.le.trans hs1T
  have hST' : S ≤ T := hST.le
  have ht1T : t₁ ≤ T' := hT'.le
  have ht0T : t₀ ≤ T' := h01'.le.trans ht1T
  have RX : Ridge X z := hz.nice.ridge z
  have RZ : Ridge Z w := hw.nice.ridge w
  have δ0 : dz (ε s₀) = s₀ := (hε s₀ hs0T).2.1
  have δ1 : dz (ε s₁) = s₁ := (hε s₁ hs1T).2.1
  have hε01 : ε s₀ < ε s₁ := εs hs0T hs1T h01
  -- the shared stretch in the plane
  have F1 : Fol X A.pos (ε s₀) (ε s₁) dz :=
    ⟨dzc.continuousOn, dzs.mono fun r hr => hr.2.trans (hε s₁ hs1T).1,
      fun r hr => (hdz r (hr.2.trans (hε s₁ hs1T).1)).2.2⟩
  have F2 : Fol A.pos C.pos (dz (ε s₀)) (dz (ε s₁)) ς := by rw [δ0, δ1]; exact hς
  have F3 : Fol C.pos Z (ς (dz (ε s₀))) (ς (dz (ε s₁))) ε' := by
    rw [δ0, δ1, ς0, ς1]
    exact ⟨ε'c.continuousOn, ε's.mono fun r hr => hr.2.trans ht1T,
      fun r hr => (hε' r (hr.2.trans ht1T)).2.2⟩
  have F : Fol X Z (ε s₀) (ε s₁) (ε' ∘ ς ∘ dz) := fol_trans (fol_trans F1 F2) F3
  have F0 : (ε' ∘ ς ∘ dz) (ε s₀) = ε' t₀ := by simp only [Function.comp_apply, δ0, ς0]
  have hco : Co X Z (ε s₀) (ε' t₀) := ⟨ε s₁, hε01, _, F0, F⟩
  have hεS : ε s₁ < ε S := εs hs1T hST' hlt
  obtain ⟨σ, σ0, hσ⟩ := follow (x := X) (y := Z) (s := ε s₀) (t := ε' t₀) (B := ε S)
    RX.cont.continuousOn RZ.cont (fun b _ => RZ.arc b)
    (fun r _ hcon => not_tendsto_nhds_of_tendsto_atTop
      (tendsto_norm_cobounded_atTop.comp RZ.top) _ hcon.norm)
    (fun x _ y _ hxy hco => (hCR x y hxy).keep hco) hco
  have hσ1 : σ (ε s₁) = ε' t₁ := by
    have h1 := fol_eqOn (y := Z) (by rw [σ0]; exact fun b _ => RZ.arc b)
      (hσ.mono' le_rfl hεS.le) F (σ0.trans F0.symm) (right_mem_Icc.2 hε01.le)
    rw [h1]
    simp only [Function.comp_apply, δ1, ς1]
  have h1S : ε s₁ ∈ Icc (ε s₀) (ε S) := ⟨hε01.le, hεS.le⟩
  have hSS : ε S ∈ Icc (ε s₀) (ε S) := right_mem_Icc.2 (hε01.le.trans hεS.le)
  have h0S : ε s₀ ∈ Icc (ε s₀) (ε S) := left_mem_Icc.2 (hε01.le.trans hεS.le)
  have hin : σ (ε S) < T1' := by
    refine hexit _ fun q hq => hKa' ?_
    rcases le_or_gt q (ε' t₁) with h | h
    · have hqT : q ≤ T1' := h.trans (hε' t₁ ht1T).1
      have hdq : dw q ≤ t₁ := (dwm h).trans_eq (hε' t₁ ht1T).2.1
      refine Or.inl (mem_insert_of_mem _ ⟨dw q, hdq, ?_⟩)
      have h2 := (hdw q hqT).2.2
      rw [hCp _ (low_alive ht1 hdq)] at h2
      rw [← h2, add_sub_cancel_right]
    · rw [← hσ1] at h
      obtain ⟨m, hm, rfl⟩ := intermediate_value_Icc hεS.le
        (hσ.cont.mono (Icc_subset_Icc hε01.le le_rfl)) ⟨h.le, hq⟩
      have hmT : m ≤ T1 := hm.2.trans (hε S hST').1
      have hdm : dz m ≤ S := by
        have h3 : dz m ≤ dz (ε S) := by
          rcases hm.2.lt_or_eq with h4 | h4
          · exact (dzs hmT (hε S hST').1 h4).le
          · rw [h4]
        exact h3.trans_eq (hε S hST').2.1
      refine Or.inr ⟨pz (dz m), hKzp _ hdm, ?_⟩
      have h2 := (hdz m hmT).2.2
      rw [hAp _ (low_alive hS hdm)] at h2
      rw [hσ.pos m ⟨hε01.le.trans hm.1, hm.2⟩, ← h2]
      ring
  have G1 : Fol A.pos X s₀ S ε :=
    ⟨εc.continuousOn, εs.mono fun r hr => hr.2.trans hST', fun r hr => (hε r (hr.2.trans hST')).2.2⟩
  have G3 : Fol Z C.pos (σ (ε s₀)) (σ (ε S)) dw :=
    ⟨dwc.continuousOn, dws.mono fun r hr => hr.2.trans hin.le,
      fun r hr => (hdw r (hr.2.trans hin.le)).2.2⟩
  have G : Fol A.pos C.pos s₀ S (dw ∘ σ ∘ ε) := fol_trans (fol_trans G1 hσ) G3
  have τ0 : (dw ∘ σ ∘ ε) s₀ = t₀ := by
    simp only [Function.comp_apply, σ0]; exact (hε' t₀ ht0T).2.1
  have τ1 : (dw ∘ σ ∘ ε) s₁ = t₁ := by
    simp only [Function.comp_apply, hσ1]; exact (hε' t₁ ht1T).2.1
  have hlast : t₁ < (dw ∘ σ ∘ ε) S := by
    have h1 := G.mono (show s₁ ∈ Icc s₀ S from ⟨h01.le, hlt.le⟩)
      (right_mem_Icc.2 (h01.le.trans hlt.le)) hlt
    rwa [τ1] at h1
  have hlive : (dw ∘ σ ∘ ε) S ∈ IGBlueprint.Lib.N25_6Fin.Alive (around hWin w) δ :=
    low_alive hTa' (hdw _ hin.le).1
  refine ⟨_, hlive, hlast, ?_⟩
  have h1 := arc_of_fol (h01.trans hlt) (contA S hS s₀) (contC _ hlive _ |> fun h => by
    rwa [τ0]) G
  rw [τ0] at h1
  exact h1
/-- Two interior rays of one angle which share a stretch share everything which follows. -/
theorem rays_no_separate {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k θ : ℝ) (z w : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (γ δ : Ω → Ray)
    (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (hδ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P w θ h δ) :
    ∀ᵐ ω ∂P,
      let A := Passage.ray hWin z (γ ω) k θ
      let C := Passage.ray hWin w (δ ω) k θ
      ∀ s₀ s₁ t₀ t₁ : ℝ, s₀ < s₁ → t₀ < t₁ → s₁ ∈ A.I → t₁ ∈ C.I → A.piece s₀ s₁ = C.piece t₀ t₁ →
        (∀ S ∈ A.I, s₁ < S → ∃ T ∈ C.I, t₁ < T ∧ A.piece s₀ S = C.piece t₀ T) ∧
        (∀ T ∈ C.I, t₁ < T → ∃ S ∈ A.I, s₁ < S ∧ A.piece s₀ S = C.piece t₀ T) := by
  have hp : (Seed.flow k 0 0).good := good hk
  have h27 : IGBlueprint.Lib.N28_4Fin.Frozen27_5 := IGBlueprint.Lib.N29_12Fin.frozen27_5
  have h28 : IGBlueprint.Lib.N28_4Fin.Frozen28_2 := IGBlueprint.n28_2
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := IGBlueprint.Lib.N28_4Fin.graph28_3 h27 h28 hk
  have hgex : ∀ a o : Finset (ℕ × ℕ), ∃ g' : ModField (cw o) (sd k).r → Curve,
      Pr (cw a) (cw o) → Measurable g' ∧
        ∀ᵐ y ∂entrance (sd k), y.1.exitPath (cw a) = g' (y.2.part (cw o)) := by
    intro a o
    by_cases hP : Pr (cw a) (cw o)
    · obtain ⟨g', h1, h2⟩ := plane_fun hk hG a o hP
      exact ⟨g', fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => default, fun h => absurd h hP⟩
  choose g hg using hgex
  have hcn : IsConnected (points (hWin : Window)) := IGBlueprint.Lib.N4_1.isConnected_H
  have hharm := (IGBlueprint.Lib.N42_1WordField.steps_mean_spec hb).1
  have hfit : (Background.proper hWin b.mean).fits (.flow k 0 0) :=
    ⟨.inl ⟨IGBlueprint.Lib.N6_4Fin.greenian_hWin, IGBlueprint.Lib.N25_6Fin.hWin_ne_top, hharm, rfl⟩,
      hcn, fun h => absurd h IGBlueprint.Lib.N25_6Fin.hWin_ne_top⟩
  -- what is used of each of the two rays
  have key : ∀ (u : ℂ) (η : Ω → Ray),
      RaySample (Background.proper hWin b.mean) (.flow k 0 0) P u θ h η →
      ∀ᵐ ω ∂P, Src k θ g (h ω) u (η ω) := by
    intro u η hη
    have hu : u ∈ points (hWin : Window) := hη.1
    have hU := IGBlueprint.Lib.N30_2Around.properData_around (z := u) (U := hWin) (m := b.mean)
      (θ * (Seed.flow k 0 0).σ) IGBlueprint.Lib.N6_4Fin.greenian_hWin
      IGBlueprint.Lib.N25_6Fin.hWin_ne_top hcn hharm hu
    have hlawη : HasLawOn P (fun ω => (η ω, moveField (around hWin u) u
        (θ * (Seed.flow k 0 0).σ) (h ω)))
        (IGBlueprint.maximal (sd k) (around hWin u)
          (fun v => b.mean (v + u) + θ * (Seed.flow k 0 0).σ)) := by
      have h1 := hη.2.2
      exact (ite_eq_right (show (Background.proper hWin b.mean).U ≠ ⊤ from
        IGBlueprint.Lib.N25_6Fin.hWin_ne_top) ▸ h1 : _)
    have hread : ∀ᵐ ω ∂P, ∀ a o : Finset (ℕ × ℕ), Pr (cw a) (cw o) →
        insideCompactly (cw o) (around hWin u) →
        (Ray.stop (around hWin u) (cw a) (η ω)).exitPath (cw a) =
          g a o (reduceField (sd k).r (restrictField (cw o)
            (moveField (around hWin u) u (θ * (sd k).σ) (h ω)))) := by
      refine ae_all_iff.2 fun a => ae_all_iff.2 fun o => ?_
      by_cases hP : Pr (cw a) (cw o)
      · by_cases hO : insideCompactly (cw o) (around hWin u)
        · filter_upwards [dom_read hk hF hU hP hO (hg a o hP).2 hlawη] with ω hω _ _
          exact hω
        · exact Eventually.of_forall fun _ _ h => absurd h hO
      · exact Eventually.of_forall fun _ h => absurd h hP
    filter_upwards [ae_rg_one hp hfit hη,
      IGBlueprint.Lib.N28_2Fin.ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of
        IGBlueprint.Lib.N23_1Fin.n23_1 hp (show (Seed.flow k 0 0).q < 4 from hk.2) hfit hη,
      hread] with ω h1 h2 h3
    exact ⟨hu, h1, h2, h3⟩
  -- the plane field near a window
  set Q : PlaneField → Prop := fun Y => (Pl k θ F g Y z ∧ Pl k θ F g Y w) ∧
    (∀ s t, ln F θ z Y s = ln F θ w Y t → CR (ln F θ z Y) (ln F θ w Y) s t) ∧
    (∀ s t, ln F θ w Y s = ln F θ z Y t → CR (ln F θ w Y) (ln F θ z Y) s t) with hQdef
  have hQ : ∀ᵐ Y ∂plaw (sd k), Q Y := by
    have hpl : ∀ u : ℂ, ∀ᵐ Y ∂plaw (sd k), Pl k θ F g Y u := by
      intro u
      have hread : ∀ᵐ Y ∂plaw (sd k), ∀ a o : Finset (ℕ × ℕ), Pr (cw a) (cw o) →
          (ray F θ u Y).exitPath (cw a) =
            g a o ((nf (sd k).r u (θ * (sd k).σ) Y).part (cw o)) := by
        refine ae_all_iff.2 fun a => ae_all_iff.2 fun o => ?_
        by_cases hP : Pr (cw a) (cw o)
        · have h1 : ∀ᵐ Y ∂plaw (sd k), (ray F θ u Y).exitPath (cw a) =
              g a o ((nf (sd k).r u (θ * (sd k).σ) Y).part (cw o)) :=
            ae_read hp hF u (θ * (sd k).σ)
              (Q := fun y => y.1.exitPath (cw a) = g a o (y.2.part (cw o))) (hg a o hP).2
          filter_upwards [h1] with Y hY _
          exact hY
        · exact Eventually.of_forall fun _ h => absurd h hP
      filter_upwards [ae_ray hk hF θ u, hread] with Y h1 h2
      exact ⟨h1, h2⟩
    filter_upwards [hpl z, hpl w, ae_contact h27 h28 hk hG hF θ z w,
      ae_contact h27 h28 hk hG hF θ w z] with Y h1 h2 h3 h4
    exact ⟨⟨h1, h2⟩, fun s t h => (h3 s t h).1, fun s t h => (h4 s t h).1⟩
  have hcarry := ae_carry_fld hp hfit hQ
  have hlawb : (Background.proper hWin b.mean).law = b.law :=
    ite_eq_right IGBlueprint.Lib.N25_6Fin.hWin_ne_top
  rw [hlawb, ← hlaw.2] at hcarry
  filter_upwards [key z γ hγ, key w δ hδ, ae_of_ae_map hlaw.1 hcarry] with ω hs ht hc
  intro A C s₀ s₁ t₀ t₁ h01 h01' hs1 ht1 heq
  constructor
  · intro S hS hlt
    exact go (F := F) hk hs ht (fun c hne hin => by
      obtain ⟨Y, ⟨⟨hz, hw⟩, c1, -⟩, hf⟩ := hc c hne hin
      exact ⟨Y, hz, hw, c1, hf⟩) h01 h01' hs1 ht1 heq hS hlt
  · intro T hT hlt
    obtain ⟨S, hS, h1, h2⟩ := go (F := F) hk ht hs (fun c hne hin => by
      obtain ⟨Y, ⟨⟨hz, hw⟩, -, c2⟩, hf⟩ := hc c hne hin
      exact ⟨Y, hw, hz, c2, hf⟩) h01' h01 ht1 hs1 heq.symm hT hlt
    exact ⟨S, hS, h1, h2.symm⟩

/-- Every visit of a boundary line to the domain is joined by a ray from the dense list, which follows
the line.  This is used as a premise. -/
def CoverShared : Prop :=
  ∀ (k x θ : ℝ) (b : Steps) (z : ℕ → ℂ), flowing k → b.valid → (b.word k x θ).ready →
    denseList hWin z →
    ∀ᵐ h ∂b.law, let a := sampleStage (k, b.word k x θ, IGBlueprint.Lib.N27_3.startField k x θ h)
      ∀ r u v : ℝ≥0, r < u → u < v → (v : ℝ≥0∞) < a.life →
      a.η '' Icc r v ⊆ H → ∀ O ∈ 𝓝 (a.η r + (x : ℂ)),
      ∃ i, ∃ s ∈ Ioo r u, ∃ clk : ℝ → ℝ, ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧
        Iic t₂ ⊆ (Passage.ray hWin (z i) (halfRay k θ b (z i) h) k θ).I ∧
        (∀ t ≤ t₁, (Passage.ray hWin (z i) (halfRay k θ b (z i) h) k θ).pos t ∈ O) ∧
        StrictMonoOn clk (Icc t₁ t₂) ∧ ContinuousOn clk (Icc t₁ t₂) ∧ clk t₁ = s ∧ clk t₂ = v ∧
        ∀ t ∈ Icc t₁ t₂, (Passage.ray hWin (z i) (halfRay k θ b (z i) h) k θ).pos t
          = a.η (clk t).toNNReal + (x : ℂ)

/-- What is used of one interior ray. -/
private structure Good (A : Passage) : Prop where
  down : ∀ S ∈ A.I, ∀ r ≤ S, r ∈ A.I
  loc : ∀ r ∈ A.I, LocArc A.pos r
  mem : ∀ r ∈ A.I, A.pos r ∈ H

private theorem Good.cont {A : Passage} (hA : Good A) {u : ℝ} (hu : u ∈ A.I) (l : ℝ) :
    ContinuousOn A.pos (Icc l u) := fun r hr =>
  (hA.loc r (hA.down u hu r hr.2)).contAt.continuousWithinAt

private theorem ae_good {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k θ : ℝ} {z : ℂ} (hk : flowing k) {b : Steps} (hb : b.valid) {h : Ω → HField} {γ : Ω → Ray}
    (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ) :
    ∀ᵐ ω ∂P, Good (Passage.ray hWin z (γ ω) k θ) := by
  have hp : (Seed.flow k 0 0).good := good hk
  have hfit : (Background.proper hWin b.mean).fits (.flow k 0 0) :=
    ⟨.inl ⟨IGBlueprint.Lib.N6_4Fin.greenian_hWin, IGBlueprint.Lib.N25_6Fin.hWin_ne_top,
      (IGBlueprint.Lib.N42_1WordField.steps_mean_spec hb).1, rfl⟩,
      IGBlueprint.Lib.N4_1.isConnected_H, fun h => absurd h IGBlueprint.Lib.N25_6Fin.hWin_ne_top⟩
  filter_upwards [IGBlueprint.Lib.N28_2Fin.ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of
    IGBlueprint.Lib.N23_1Fin.n23_1 hp (show (Seed.flow k 0 0).q < 4 from hk.2) hfit hγ] with ω h1
  refine ⟨fun S hS r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · change S ∈ IGBlueprint.Lib.N25_6Fin.Alive (around hWin z) (γ ω) at hS
    exact low_alive hS hr
  · change r ∈ IGBlueprint.Lib.N25_6Fin.Alive (around hWin z) (γ ω) at hr
    exact locArc_of ((h1.isPath (p := sd k) (θ := θ) (j := 0)).arc r hr)
  · change r ∈ IGBlueprint.Lib.N25_6Fin.Alive (around hWin z) (γ ω) at hr
    have h2 : (Passage.ray hWin z (γ ω) k θ).pos r
        = IGBlueprint.Lib.N25_6Fin.posAt (around hWin z) (γ ω) r + z := h1.pos_eq hr
    rw [h2]
    exact mem_V.1 (h1.walks.pos_mem hr)

/-- A path which starts in the domain and ends on the real line or at infinity leaves every compact set
of the domain while it is still in the domain. -/
private theorem leave {Γ : ℝ≥0 → ℂ} {Z : ℝ≥0∞} (hc : ContinuousOn Γ {t | (t : ℝ≥0∞) ≤ Z})
    (htop : Z = ⊤ → Tendsto (pt ∘ Γ) atTop (𝓝 pole))
    (hend : ∀ T : ℝ≥0, (T : ℝ≥0∞) = Z → (Γ T).im = 0)
    {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ H) {c : ℝ≥0} (hcZ : (c : ℝ≥0∞) < Z) (hcH : Γ c ∈ H) :
    ∃ v, c < v ∧ (v : ℝ≥0∞) < Z ∧ (∀ t ∈ Icc c v, Γ t ∈ H) ∧ Γ v ∉ K := by
  have far : ∃ w, c < w ∧ (w : ℝ≥0∞) < Z ∧ Γ w ∉ K := by
    by_cases hZ : Z = ⊤
    · have h1 : ∀ᶠ t in atTop, pt (Γ t) ∈ (pt '' K)ᶜ := by
        refine htop hZ (IsOpen.mem_nhds ?_ ?_)
        · exact (hK.image OnePoint.continuous_coe).isClosed.isOpen_compl
        · rintro ⟨u, -, hu⟩; exact OnePoint.coe_ne_infty u hu
      obtain ⟨w, h2, h3⟩ := (h1.and (eventually_gt_atTop c)).exists
      exact ⟨w, h3, by rw [hZ]; exact ENNReal.coe_lt_top, fun h => h2 ⟨_, h, rfl⟩⟩
    · obtain ⟨T, hT⟩ : ∃ T : ℝ≥0, (T : ℝ≥0∞) = Z := ⟨Z.toNNReal, ENNReal.coe_toNNReal hZ⟩
      have hTK : Γ T ∉ K := fun h => by
        have h1 : 0 < (Γ T).im := hKH h
        rw [hend T hT] at h1; exact lt_irrefl _ h1
      have hcT : c < T := by rw [← hT] at hcZ; exact_mod_cast hcZ
      have h1 : ContinuousWithinAt Γ (Iio T) T :=
        (hc T hT.le).mono fun t ht => by
          show (t : ℝ≥0∞) ≤ Z
          rw [← hT]; exact_mod_cast (le_of_lt ht)
      have : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨c, hcT⟩
      have h2 : ∀ᶠ t in 𝓝[<] T, Γ t ∈ Kᶜ := h1 (hK.isClosed.isOpen_compl.mem_nhds hTK)
      have h3 : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo c T := Ioo_mem_nhdsLT hcT
      obtain ⟨w, h4, h5⟩ := (h2.and h3).exists
      exact ⟨w, h5.1, by rw [← hT]; exact_mod_cast h5.2, h4⟩
  obtain ⟨w, hcw, hwZ, hwK⟩ := far
  have hsub : Icc c w ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ Z} := fun t ht =>
    le_trans (by exact_mod_cast ht.2) hwZ.le
  set F := Icc c w ∩ Γ ⁻¹' Hᶜ with hF
  by_cases hne : F.Nonempty
  swap
  · refine ⟨w, hcw, hwZ, fun t ht => ?_, hwK⟩
    by_contra h
    exact hne ⟨t, ht, h⟩
  have hFc : IsClosed F := (hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc
    QuantumZipper.isOpen_H.isClosed_compl
  have hFk : IsCompact F := isCompact_Icc.of_isClosed_subset hFc inter_subset_left
  obtain ⟨ρ, hρ, hmin⟩ := hFk.exists_isLeast hne
  have hcρ : c < ρ := lt_of_le_of_ne hρ.1.1 fun h => hρ.2 (h ▸ hcH)
  have hρK : Γ ρ ∉ K := fun h => hρ.2 (hKH h)
  have hρZ : (ρ : ℝ≥0∞) < Z := lt_of_le_of_lt (by exact_mod_cast hρ.1.2) hwZ
  have h1 : ContinuousWithinAt Γ (Iio ρ) ρ :=
    (hc ρ hρZ.le).mono fun t ht => le_trans (by exact_mod_cast (le_of_lt ht)) hρZ.le
  have : (𝓝[<] ρ).NeBot := nhdsLT_neBot_of_exists_lt ⟨c, hcρ⟩
  have h2 : ∀ᶠ t in 𝓝[<] ρ, Γ t ∈ Kᶜ := h1 (hK.isClosed.isOpen_compl.mem_nhds hρK)
  have h3 : ∀ᶠ t in 𝓝[<] ρ, t ∈ Ioo c ρ := Ioo_mem_nhdsLT hcρ
  obtain ⟨v, h4, h5⟩ := (h2.and h3).exists
  refine ⟨v, h5.1, lt_trans (by exact_mod_cast h5.2) hρZ, fun t ht => ?_, h4⟩
  by_contra h
  have htF : t ∈ F := ⟨⟨ht.1, ht.2.trans (h5.2.le.trans hρ.1.2)⟩, h⟩
  exact absurd (hmin htF) (not_le.2 (lt_of_le_of_lt ht.2 h5.2))

/-- The inverse of a continuous increasing function on an interval. -/
private theorem inv_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (fc : ContinuousOn f (Icc a b))
    (fm : StrictMonoOn f (Icc a b)) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc (f a) (f b)) ∧ StrictMonoOn g (Icc (f a) (f b)) ∧
      (∀ t ∈ Icc (f a) (f b), g t ∈ Icc a b ∧ f (g t) = t) ∧ ∀ u ∈ Icc a b, g (f u) = u := by
  have surj : SurjOn f (Icc a b) (Icc (f a) (f b)) := intermediate_value_Icc hab fc
  set g : ℝ → ℝ := Function.invFunOn f (Icc a b) with hg
  have h1 : ∀ t ∈ Icc (f a) (f b), g t ∈ Icc a b ∧ f (g t) = t := fun t ht =>
    ⟨Function.invFunOn_mem (surj ht), Function.invFunOn_eq (surj ht)⟩
  have h2 : ∀ u ∈ Icc a b, g (f u) = u := fun u hu => fm.injOn.leftInvOn_invFunOn hu
  refine ⟨g, ?_, fun p hp q hq hpq => ?_, h1, h2⟩
  · refine continuousOn_iff_isClosed.2 fun C hC => ⟨f '' (C ∩ Icc a b), ?_, ?_⟩
    · exact ((isCompact_Icc.inter_left hC).image_of_continuousOn
        (fc.mono inter_subset_right)).isClosed
    · ext t
      constructor
      · rintro ⟨ht, htI⟩
        exact ⟨⟨g t, ⟨ht, (h1 t htI).1⟩, (h1 t htI).2⟩, htI⟩
      · rintro ⟨⟨u, hu, rfl⟩, htI⟩
        refine ⟨?_, htI⟩
        show g (f u) ∈ C
        rw [h2 u hu.2]; exact hu.1
  · by_contra h
    have := fm.monotoneOn (h1 q hq).1 (h1 p hp).1 (not_lt.1 h)
    rw [(h1 p hp).2, (h1 q hq).2] at this
    exact absurd this (not_le.2 hpq)

private theorem fol_inv {α β : ℝ → ℂ} {p u : ℝ} {φ : ℝ → ℝ} (h : Fol α β p u φ) (hpu : p ≤ u) :
    ∃ ψ, Fol β α (φ p) (φ u) ψ ∧ ∀ r ∈ Icc p u, ψ (φ r) = r := by
  obtain ⟨g, gc, gm, g1, g2⟩ := inv_Icc hpu h.cont h.mono
  refine ⟨g, ⟨gc, gm, fun r hr => ?_⟩, g2⟩
  have h1 := h.pos (g r) (g1 r hr).1
  rw [(g1 r hr).2] at h1
  exact h1.symm

/-- The ray `A` and the line which `B` reads do not separate, given rays `D i` which join the line. -/
private theorem follow_line {A B : Passage} {D : ℕ → Passage} {Γ : ℝ≥0 → ℂ} {Z : ℝ≥0∞} {τ : ℝ → ℝ≥0}
    (hA : Good A) (hD : ∀ i, Good (D i))
    (hB : IGBlueprint.Lib.N27_4Fin.Rides B Γ Z τ)
    (hc : ContinuousOn Γ {t | (t : ℝ≥0∞) ≤ Z})
    (htop : Z = ⊤ → Tendsto (pt ∘ Γ) atTop (𝓝 pole))
    (hend : ∀ T : ℝ≥0, (T : ℝ≥0∞) = Z → (Γ T).im = 0)
    (hcov : ∀ r u v : ℝ≥0, r < u → u < v → (v : ℝ≥0∞) < Z → (∀ t ∈ Icc r v, Γ t ∈ H) →
      ∃ i, ∃ s ∈ Ioo r u, ∃ clk : ℝ → ℝ, ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧ Iic t₂ ⊆ (D i).I ∧
        StrictMonoOn clk (Icc t₁ t₂) ∧ ContinuousOn clk (Icc t₁ t₂) ∧ clk t₁ = s ∧ clk t₂ = v ∧
        ∀ t ∈ Icc t₁ t₂, (D i).pos t = Γ (clk t).toNNReal)
    (hray : ∀ i, ∀ s₀ s₁ t₀ t₁ : ℝ, s₀ < s₁ → t₀ < t₁ → s₁ ∈ A.I → t₁ ∈ (D i).I →
      A.piece s₀ s₁ = (D i).piece t₀ t₁ →
      (∀ S ∈ A.I, s₁ < S → ∃ T ∈ (D i).I, t₁ < T ∧ A.piece s₀ S = (D i).piece t₀ T) ∧
      (∀ T ∈ (D i).I, t₁ < T → ∃ S ∈ A.I, s₁ < S ∧ A.piece s₀ S = (D i).piece t₀ T))
    {s₀ s₁ t₀ t₁ : ℝ} (h01 : s₀ < s₁) (h01' : t₀ < t₁) (hs1 : s₁ ∈ A.I) (ht0 : t₀ ∈ B.I)
    (ht1 : t₁ ∈ B.I) (heq : A.piece s₀ s₁ = B.piece t₀ t₁) :
    (∀ S ∈ A.I, s₁ < S → ∃ T ∈ B.I, t₁ < T ∧ A.piece s₀ S = B.piece t₀ T) ∧
    (∀ T ∈ B.I, t₁ < T → (∀ q ∈ Icc t₁ T, B.pos q ∈ H) →
      ∃ S ∈ A.I, s₁ < S ∧ A.piece s₀ S = B.piece t₀ T) := by
  rw [hB.I] at ht0 ht1
  have Ico_of : ∀ q ∈ Ioo (0 : ℝ) 1, q ∈ Ico (0 : ℝ) 1 := fun q hq => ⟨hq.1.le, hq.2⟩
  -- the line is simple and continuous
  have binj : InjOn B.pos (Ico 0 1) := fun p hp q hq he => by
    rw [hB.pos p hp, hB.pos q hq] at he
    exact hB.mono.injOn hp hq (hB.inj (hB.lt p hp) (hB.lt q hq) he)
  have bcont : ContinuousOn B.pos (Ico 0 1) :=
    (hB.path.comp hB.cont fun u hu => hB.lt u hu).congr hB.pos
  have bIcc : ∀ l u : ℝ, 0 ≤ l → u < 1 → Icc l u ⊆ Ico (0 : ℝ) 1 := fun l u hl hu q hq =>
    ⟨hl.trans hq.1, hq.2.trans_lt hu⟩
  have bloc : ∀ q ∈ Ioo (0 : ℝ) 1, LocArc B.pos q := fun q hq => by
    have h1 : 0 < min q (1 - q) / 2 := by
      have := lt_min hq.1 (sub_pos.2 hq.2); linarith
    have h2 : Icc (q - min q (1 - q) / 2) (q + min q (1 - q) / 2) ⊆ Ico (0 : ℝ) 1 :=
      bIcc _ _ (by linarith [min_le_left q (1 - q), hq.1])
        (by linarith [min_le_right q (1 - q), hq.2])
    exact ⟨_, h1, bcont.mono h2, binj.mono h2⟩
  have bpiece : ∀ l u, 0 ≤ l → u < 1 → ContinuousOn B.pos (Icc l u) := fun l u hl hu =>
    bcont.mono (bIcc l u hl hu)
  obtain ⟨ς, ς0, ς1, hς⟩ := fol_of_arcs (α := A.pos) (β := B.pos) h01 h01' (hA.cont hs1 s₀)
    (fun q hq => hA.loc q (hA.down s₁ hs1 q hq.2.le)) (bpiece t₀ t₁ ht0.1.le ht1.2)
    (fun q hq => bloc q ⟨ht0.1.trans hq.1, hq.2.trans ht1.2⟩) heq
  set c := τ t₀ with hc0
  set c₁ := τ t₁ with hc1
  have hcc : c < c₁ := hB.mono (Ico_of _ ht0) (Ico_of _ ht1) h01'
  have hcZ : (c₁ : ℝ≥0∞) < Z := hB.lt t₁ (Ico_of _ ht1)
  -- the shared stretch is in the domain
  have shared : ∀ t ∈ Icc c c₁, Γ t ∈ H := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := intermediate_value_Icc h01'.le
      (hB.cont.mono (bIcc t₀ t₁ ht0.1.le ht1.2)) ht
    have hq' : q ∈ Ico (0 : ℝ) 1 := bIcc t₀ t₁ ht0.1.le ht1.2 hq
    obtain ⟨r, hr, -, h2⟩ := Fol.img hς h01.le (q := q) (by rw [ς0, ς1]; exact hq)
    rw [← hB.pos q hq', h2]
    exact hA.mem r (hA.down s₁ hs1 r hr.2)
  -- a ray which joins the line inside the shared stretch and follows it up to the time `U`
  have both : ∀ U ∈ Ioo (0 : ℝ) 1, t₁ < U → (∀ t ∈ Icc c₁ (τ U), Γ t ∈ H) →
      ∃ i, ∃ p ∈ Ioo t₀ t₁, ∃ β ∈ Ioo s₀ s₁, ∃ φ : ℝ → ℝ, ς β = p ∧ φ U ∈ (D i).I ∧
        Fol B.pos (D i).pos p U φ ∧ A.piece β s₁ = (D i).piece (φ p) (φ t₁) := by
    intro U hU htU hH
    have hcv : c₁ < τ U := hB.mono (Ico_of _ ht1) (Ico_of _ hU) htU
    have hH' : ∀ t ∈ Icc c (τ U), Γ t ∈ H := fun t ht => by
      rcases le_total t c₁ with h | h
      · exact shared t ⟨ht.1, h⟩
      · exact hH t ⟨h, ht.2⟩
    obtain ⟨i, s, hs, clk, e₁, e₂, he, hsub, cm, cc, k1, k2, kp⟩ :=
      hcov c c₁ (τ U) hcc hcv (hB.lt U (Ico_of _ hU)) hH'
    have fc : ContinuousOn (fun u => (τ u : ℝ)) (Ico 0 1) :=
      NNReal.continuous_coe.comp_continuousOn hB.cont
    obtain ⟨p, hp, hps⟩ := intermediate_value_Icc h01'.le
      (fc.mono (bIcc t₀ t₁ ht0.1.le ht1.2)) (show (s : ℝ) ∈ Icc (τ t₀ : ℝ) (τ t₁) from
        ⟨by exact_mod_cast hs.1.le, by exact_mod_cast hs.2.le⟩)
    have hps' : τ p = s := NNReal.coe_injective hps
    have hpo : p ∈ Ioo t₀ t₁ := by
      refine ⟨lt_of_le_of_ne hp.1 fun h => ?_, lt_of_le_of_ne hp.2 fun h => ?_⟩
      · rw [← h] at hps'; exact hs.1.ne hps'
      · rw [h] at hps'; exact hs.2.ne' hps'
    obtain ⟨β, hβ, hβp⟩ := intermediate_value_Icc h01.le hς.cont
      (show p ∈ Icc (ς s₀) (ς s₁) by rw [ς0, ς1]; exact hp)
    have hβo : β ∈ Ioo s₀ s₁ := by
      refine ⟨lt_of_le_of_ne hβ.1 fun h => ?_, lt_of_le_of_ne hβ.2 fun h => ?_⟩
      · rw [← h, ς0] at hβp; exact hpo.1.ne hβp
      · rw [h, ς1] at hβp; exact hpo.2.ne' hβp
    obtain ⟨g, gc, gm, g1, g2⟩ := inv_Icc he.le cc cm
    rw [k1, k2] at gc gm g1
    have hpU : p ≤ U := hpo.2.le.trans htU.le
    have hpI : Icc p U ⊆ Ico (0 : ℝ) 1 := bIcc p U (ht0.1.le.trans hpo.1.le) hU.2
    have hmap : MapsTo (fun u => (τ u : ℝ)) (Icc p U) (Icc (s : ℝ) (τ U : ℝ)) := fun u hu => by
      constructor
      · rw [← hps']
        exact NNReal.coe_le_coe.2 (hB.mono.monotoneOn (hpI (left_mem_Icc.2 hpU)) (hpI hu) hu.1)
      · exact NNReal.coe_le_coe.2 (hB.mono.monotoneOn (hpI hu) (hpI (right_mem_Icc.2 hpU)) hu.2)
    set φ : ℝ → ℝ := fun u => g (τ u) with hφ
    have F : Fol B.pos (D i).pos p U φ := by
      refine ⟨gc.comp (fc.mono hpI) hmap, fun a ha b hb hab => ?_, fun r hr => ?_⟩
      · exact gm (hmap ha) (hmap hb) (NNReal.coe_lt_coe.2 (hB.mono (hpI ha) (hpI hb) hab))
      · have h1 := g1 _ (hmap hr)
        have h2 := kp _ h1.1
        rw [h1.2, Real.toNNReal_coe] at h2
        exact h2.trans (hB.pos r (hpI hr)).symm
    have hφU : φ U = e₂ := by
      show g (τ U) = e₂
      rw [← k2, g2 e₂ (right_mem_Icc.2 he.le)]
    have hUI : φ U ∈ (D i).I := hφU ▸ hsub self_mem_Iic
    refine ⟨i, p, hpo, β, hβo, φ, hβp, hUI, F, ?_⟩
    have F1 : Fol B.pos (D i).pos (ς β) (ς s₁) φ := by
      rw [hβp, ς1]; exact F.mono' le_rfl htU.le
    have F2 := fol_trans (hς.mono' hβo.1.le le_rfl) F1
    have h1 : φ t₁ ∈ (D i).I := (hD i).down _ hUI _
      (F.mono.monotoneOn ⟨hpo.2.le, htU.le⟩ (right_mem_Icc.2 hpU) htU.le)
    have e0 : (φ ∘ ς) β = φ p := by rw [Function.comp_apply, hβp]
    have e1 : (φ ∘ ς) s₁ = φ t₁ := by rw [Function.comp_apply, ς1]
    have h2 := arc_of_fol (β := (D i).pos) hβo.2 (hA.cont hs1 β)
      (by rw [e1]; exact (hD i).cont h1 _) F2
    rw [e0, e1] at h2
    exact h2
  -- from matched pieces of `A` and of the ray to matched pieces of `A` and of the line
  have glue : ∀ (i : ℕ) (p β U S T' : ℝ) (φ : ℝ → ℝ), p ∈ Ioo t₀ t₁ → β ∈ Ioo s₀ s₁ →
      U ∈ Ioo (0 : ℝ) 1 → t₁ < U → ς β = p → φ U ∈ (D i).I → Fol B.pos (D i).pos p U φ →
      S ∈ A.I → s₁ < S → φ t₁ < T' → T' ≤ φ U → A.piece β S = (D i).piece (φ p) T' →
      ∃ T ∈ B.I, t₁ < T ∧ A.piece s₀ S = B.piece t₀ T ∧ (T' = φ U → T = U) := by
    intro i p β U S T' φ hp hβ hU htU hβp hUI F hS hlt h1 h2 h3
    have hpU : p ≤ U := hp.2.le.trans htU.le
    have hpI : Icc p U ⊆ Ico (0 : ℝ) 1 := bIcc p U (ht0.1.le.trans hp.1.le) hU.2
    have hT' : T' ∈ (D i).I := (hD i).down _ hUI _ h2
    have hφpt : φ p < φ t₁ := F.mono (left_mem_Icc.2 hpU) ⟨hp.2.le, htU.le⟩ hp.2
    have hβS : β < S := hβ.2.trans hlt
    obtain ⟨χ, χ0, χ1, hχ⟩ := fol_of_arcs (α := A.pos) (β := (D i).pos) hβS (hφpt.trans h1)
      (hA.cont hS β) (fun q hq => hA.loc q (hA.down S hS q hq.2.le)) ((hD i).cont hT' _)
      (fun q hq => (hD i).loc q ((hD i).down _ hT' q hq.2.le)) h3
    obtain ⟨ψ, hψ, ψφ⟩ := fol_inv F hpU
    have ψ0 : ψ (φ p) = p := ψφ p (left_mem_Icc.2 hpU)
    have ψ1 : Fol (D i).pos B.pos (χ β) (χ S) ψ := by
      rw [χ0, χ1]; exact hψ.mono' le_rfl h2
    have G := fol_trans hχ ψ1
    have Gβ : (ψ ∘ χ) β = p := by rw [Function.comp_apply, χ0, ψ0]
    have hmem : ∀ r ∈ Icc β S, (ψ ∘ χ) r ∈ Icc p U := fun r hr => by
      have h4 : χ r ∈ Icc (φ p) (φ U) := by
        have := hχ.maps hr
        rw [χ0, χ1] at this
        exact ⟨this.1, this.2.trans h2⟩
      have h5 := hψ.maps h4
      rwa [ψ0, ψφ U (right_mem_Icc.2 hpU)] at h5
    have Gs1 : (ψ ∘ χ) s₁ = t₁ := by
      have h4 := G.pos s₁ ⟨hβ.2.le, hlt.le⟩
      have h5 := hς.pos s₁ (right_mem_Icc.2 h01.le)
      rw [ς1] at h5
      exact binj (hpI (hmem s₁ ⟨hβ.2.le, hlt.le⟩)) (Ico_of _ ht1) (h4.trans h5.symm)
    have J := Fol.glue (hς.mono' le_rfl hβ.2.le) G hβ.1.le hβS.le (hβp.trans Gβ.symm)
    set g : ℝ → ℝ := fun r => if r ≤ β then ς r else (ψ ∘ χ) r with hg
    have g0 : g s₀ = t₀ := by rw [show g s₀ = ς s₀ from ite_eq_left hβ.1.le, ς0]
    have gS : g S = (ψ ∘ χ) S := ite_eq_right (not_le.2 hβS)
    have hSm := hmem S (right_mem_Icc.2 hβS.le)
    have htT : t₁ < g S := by
      rw [gS, ← Gs1]
      exact G.mono ⟨hβ.2.le, hlt.le⟩ (right_mem_Icc.2 hβS.le) hlt
    have hTU : g S ≤ U := gS ▸ hSm.2
    refine ⟨g S, ?_, htT, ?_, fun h => ?_⟩
    · rw [hB.I]
      exact ⟨(ht1.1.trans htT), hTU.trans_lt hU.2⟩
    · have h4 := arc_of_fol (β := B.pos) (h01.trans hlt) (hA.cont hS s₀)
        (by rw [g0]; exact bpiece t₀ (g S) ht0.1.le (hTU.trans_lt hU.2)) J
      rw [g0] at h4
      exact h4
    · rw [gS, Function.comp_apply, χ1, h, ψφ U (right_mem_Icc.2 hpU)]
  constructor
  · -- the line follows the ray as far as the ray is defined
    intro S hS hlt
    set K := A.pos '' Icc s₀ S with hK
    have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn (hA.cont hS s₀)
    have hKH : K ⊆ H := by
      rintro _ ⟨r, hr, rfl⟩
      exact hA.mem r (hA.down S hS r hr.2)
    obtain ⟨v, hv, hvZ, hH, hvK⟩ := leave hc htop hend hKc hKH hcZ (shared c₁ ⟨hcc.le, le_rfl⟩)
    obtain ⟨U, hU, hUv⟩ := hB.surj v hvZ
    have htU : t₁ < U := (hB.mono.lt_iff_lt (Ico_of _ ht1) hU).1 (hUv.symm ▸ hv)
    have hUo : U ∈ Ioo (0 : ℝ) 1 := ⟨ht1.1.trans htU, hU.2⟩
    obtain ⟨i, p, hp, β, hβ, φ, hβp, hUI, F, hpc⟩ := both U hUo htU (hUv.symm ▸ hH)
    have hpU : p ≤ U := hp.2.le.trans htU.le
    have htm : t₁ ∈ Icc p U := ⟨hp.2.le, htU.le⟩
    have h1 : φ p < φ t₁ := F.mono (left_mem_Icc.2 hpU) htm hp.2
    have h2 : φ t₁ ∈ (D i).I := (hD i).down _ hUI _
      (F.mono.monotoneOn htm (right_mem_Icc.2 hpU) htU.le)
    obtain ⟨T', hT', hlt', hpc'⟩ :=
      (hray i β s₁ (φ p) (φ t₁) hβ.2 h1 hs1 h2 hpc).1 S hS hlt
    have hTU : T' ≤ φ U := by
      by_contra h
      have h3 : φ p < T' := h1.trans hlt'
      obtain ⟨χ, χ0, χ1, hχ⟩ := fol_of_arcs (α := A.pos) (β := (D i).pos) (hβ.2.trans hlt) h3
        (hA.cont hS β) (fun q hq => hA.loc q (hA.down S hS q hq.2.le)) ((hD i).cont hT' _)
        (fun q hq => (hD i).loc q ((hD i).down _ hT' q hq.2.le)) hpc'
      obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc (hβ.2.trans hlt).le hχ.cont
        (show φ U ∈ Icc (χ β) (χ S) by
          rw [χ0, χ1]
          exact ⟨F.mono.monotoneOn (left_mem_Icc.2 hpU) (right_mem_Icc.2 hpU) hpU,
            (not_le.1 h).le⟩)
      have h4 := hχ.pos r hr
      rw [hr', F.pos U (right_mem_Icc.2 hpU), hB.pos U hU, hUv] at h4
      exact hvK (h4 ▸ ⟨r, ⟨hβ.1.le.trans hr.1, hr.2⟩, rfl⟩)
    obtain ⟨T, hT, htT, hres, -⟩ :=
      glue i p β U S T' φ hp hβ hUo htU hβp hUI F hS hlt hlt' hTU hpc'
    exact ⟨T, hT, htT, hres⟩
  · -- the ray follows the line while the line stays in the domain
    intro T hT hlt hHT
    rw [hB.I] at hT
    have hH : ∀ t ∈ Icc c₁ (τ T), Γ t ∈ H := by
      intro t ht
      obtain ⟨q, hq, rfl⟩ := intermediate_value_Icc hlt.le
        (hB.cont.mono (bIcc t₁ T ht1.1.le hT.2)) ht
      rw [← hB.pos q (bIcc t₁ T ht1.1.le hT.2 hq)]
      exact hHT q hq
    obtain ⟨i, p, hp, β, hβ, φ, hβp, hUI, F, hpc⟩ := both T hT hlt hH
    have hpU : p ≤ T := hp.2.le.trans hlt.le
    have htm : t₁ ∈ Icc p T := ⟨hp.2.le, hlt.le⟩
    have h1 : φ p < φ t₁ := F.mono (left_mem_Icc.2 hpU) htm hp.2
    have h2 : φ t₁ ∈ (D i).I := (hD i).down _ hUI _
      (F.mono.monotoneOn htm (right_mem_Icc.2 hpU) hlt.le)
    have h3 : φ t₁ < φ T := F.mono htm (right_mem_Icc.2 hpU) hlt
    obtain ⟨S, hS, hltS, hpc'⟩ :=
      (hray i β s₁ (φ p) (φ t₁) hβ.2 h1 hs1 h2 hpc).2 (φ T) hUI h3
    obtain ⟨T2, hT2, -, hres, hend'⟩ :=
      glue i p β T S (φ T) φ hp hβ hT hlt hβp hUI F hS hltS h3 le_rfl hpc'
    rw [hend' rfl] at hres
    exact ⟨S, hS, hltS, hres⟩

/-- The line read on its own clock and the stage sampled from its field. -/
private theorem ae_line_data {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k x θ : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {h : Ω → HField}
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) {X : Ω → Curve}
    (hX : BoundaryLine k b x θ P h X) (hr : (b.word k x θ).ready) :
    ∀ᵐ ω ∂P, ∃ (Γ : ℝ≥0 → ℂ) (Z : ℝ≥0∞) (τ : ℝ → ℝ≥0),
      IGBlueprint.Lib.N27_4Fin.Rides (boundaryPassage k θ (X ω)) Γ Z τ ∧
      ContinuousOn Γ {t | (t : ℝ≥0∞) ≤ Z} ∧ (Z = ⊤ → Tendsto (pt ∘ Γ) atTop (𝓝 pole)) ∧
      (∀ T : ℝ≥0, (T : ℝ≥0∞) = Z → (Γ T).im = 0) ∧
      (let a := sampleStage (k, b.word k x θ, IGBlueprint.Lib.N27_3.startField k x θ (h ω));
        a.life = Z ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ Z → a.η t = Γ t - x) := by
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  obtain ⟨-, η, ζ, hF, hXe⟩ := hX
  obtain ⟨h', Y, hT, -, -, hlaw, hlawY, hae⟩ := IGBlueprint.Lib.N5_2Fin.flow_stage hk.1 hF
  have hsam := ae_of_ae_map hlaw.1
    (hlaw.2.symm ▸ IGBlueprint.Lib.N42_1Fin.sampler.2 k hko (b.word k x θ) hr)
  have hsimple := ae_of_ae_map hlawY.1
    (hlawY.2.symm ▸ IGBlueprint.Lib.N7_2Fin.ae_facts hko hr)
  filter_upwards [hXe, hae, hsam, hsimple, IGBlueprint.Lib.N5_2.ae_continuousOn hF,
    IGBlueprint.Lib.N5_2.ae_transient hk.1 hr.1 hF,
    InteractingSLE.Supp10.finiteEndpointRealStatement k hk.1 hk.2 b.value b.changes hb x θ P h hh
      η ζ hF] with ω h1 h2 h3 h4 h5 h6 h7
  obtain ⟨-, hg, hl, hη, β, hp⟩ := h2
  have hsf : h' ω = IGBlueprint.Lib.N27_3.startField k x θ (h ω) :=
    IGBlueprint.Lib.N5_2.translate_eq_pullAdd (hT ω)
  have hZ : 0 < ζ ω := by
    rw [← hl]; exact IGBlueprint.Lib.N6_2Runs.life_pos hp hr.2
  have hXY : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → η ω t = (Y ω).η t + x := fun t ht => by
    rw [hη t ht]; ring
  have hY0 : (Y ω).η 0 = 0 := by
    obtain ⟨⟨h0, -, -⟩, -⟩ := hg
    simpa using h0
  have him : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → 0 ≤ (η ω t).im := fun t ht => by
    rw [hXY t ht]
    have := hg.2.1 t (ht.trans_eq hl.symm)
    simpa using this
  have hinj : InjOn (η ω) {t | (t : ℝ≥0∞) < ζ ω} := by
    intro s hs t ht hst
    have hs' : (s : ℝ≥0∞) < ζ ω := hs
    have ht' : (t : ℝ≥0∞) < ζ ω := ht
    rw [hXY s hs'.le, hXY t ht'.le] at hst
    exact h4.2.2.1.1 (show (s : ℝ≥0∞) < (Y ω).life from hl.symm ▸ hs')
      (show (t : ℝ≥0∞) < (Y ω).life from hl.symm ▸ ht') (add_right_cancel hst)
  obtain ⟨τ, hτ⟩ := IGBlueprint.Lib.N27_4Fin.rides_ct (Γ := η ω) (ζ := ζ ω) ⟨h5, h6⟩ hinj hZ
    (by rw [hXY 0 (by simp), hY0]; simp) (fun t ht => him t ht.le) k θ
  refine ⟨η ω, ζ ω, τ, h1.symm ▸ hτ, h5, h6, fun T hT' => ?_, ?_⟩
  · exact le_antisymm (not_lt.1 (h7 T hT')) (him T hT'.le)
  · have h3' : sampleStage (k, b.word k x θ, h' ω) = Y ω := h3
    rw [hsf] at h3'
    intro a
    show a.life = ζ ω ∧ _
    rw [show a = Y ω from h3']
    exact ⟨hl, hη⟩

/-- From the continuation threshold the boundary line does not move. -/
private theorem ae_line_stuck {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k x θ : ℝ} (hk : flowing k) {b : Steps} {h : Ω → HField} {X : Ω → Curve}
    (hX : BoundaryLine k b x θ P h X) (hr : ¬(b.word k x θ).ready) :
    ∀ᵐ ω ∂P, ∃ q : Sph, ∀ t ∈ unitInterval, (X ω).run t = q := by
  obtain ⟨-, η, ζ, hF, hXe⟩ := hX
  have hwo := IGBlueprint.Lib.N5_2.word_ordered b k x θ
  obtain ⟨h', Y, -, -, -, -, -, hae⟩ := IGBlueprint.Lib.N5_2Fin.flow_stage hk.1 hF
  filter_upwards [hXe, hae] with ω h1 h2
  obtain ⟨-, -, hl, -, β, hp⟩ := h2
  have hfp := hp.isForcePath
  have hl0 : (Y ω).life = 0 := by
    by_contra hne
    refine hr ⟨hwo, fun hthr => ?_⟩
    have h5 := hfp.not_threshold (t := 0) (by simpa using pos_iff_ne_zero.2 hne)
    refine h5 ?_
    have e0 : (Y ω).W 0 = 0 := hp.1
    have e1 : (fun i => (Y ω).toDrive.left (b.word k x θ) i 0) = (b.word k x θ).xL :=
      funext fun i => hfp.vL_zero i
    have e2 : (fun j => (Y ω).toDrive.right (b.word k x θ) j 0) = (b.word k x θ).xR :=
      funext fun j => hfp.vR_zero j
    rw [e0, e1, e2]
    exact hthr
  have hζ : ζ ω = 0 := by rw [← hl, hl0]
  have hc : ∀ u, IGBlueprint.Lib.N5_2.ctFun (η ω) 0 u = pt (η ω 0) := by
    intro u
    unfold IGBlueprint.Lib.N5_2.ctFun
    split_ifs with h6 h7
    · simp
    · exact absurd h7 (by simp)
    · simp
  refine ⟨pt (η ω 0), fun t ht => ?_⟩
  rw [h1, hζ, IGBlueprint.Lib.N5_2.completedTrace_eq]
  exact IGBlueprint.Lib.N5_2Fin.run_const hc t ht

private theorem raySample_congr {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {m : ℂ → ℝ} {p : Seed}
    {z : ℂ} {θ : ℝ} {h h₂ : Ω → HField} {γ : Ω → Ray} (e : h =ᵐ[P] h₂)
    (hs : RaySample (Background.proper hWin m) p P z θ h γ) :
    RaySample (Background.proper hWin m) p P z θ h₂ γ := by
  obtain ⟨h1, h2, h3⟩ := hs
  have hU : (Background.proper hWin m).U ≠ ⊤ := IGBlueprint.Lib.N25_6Fin.hWin_ne_top
  refine ⟨h1, h2, (ite_eq_right hU).mpr ?_⟩
  have h3' := (ite_eq_right hU ▸ h3 : HasLawOn P _ _)
  have e2 : (fun ω => (γ ω, moveField (around (Background.proper hWin m).U z) z (θ * p.σ) (h ω)))
      =ᵐ[P] fun ω => (γ ω, moveField (around (Background.proper hWin m).U z) z (θ * p.σ) (h₂ ω)) := by
    filter_upwards [e] with ω hω
    rw [hω]
  exact ⟨h3'.1.congr e2, (Measure.map_congr e2.symm).trans h3'.2⟩

/-- A ray and a boundary line of one angle which share a stretch share what follows: the line while the
ray is defined, the ray while the line stays in the domain. -/
theorem ray_line_no_separate (hcov : CoverShared) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k x θ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (γ : Ω → Ray) (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (X : Ω → Curve) (hX : BoundaryLine k b x θ P h X) :
    ∀ᵐ ω ∂P,
      let A := Passage.ray hWin z (γ ω) k θ
      let B := boundaryPassage k θ (X ω)
      ∀ s₀ s₁ t₀ t₁ : ℝ, s₀ < s₁ → t₀ < t₁ → s₁ ∈ A.I → t₀ ∈ B.I → t₁ ∈ B.I →
        A.piece s₀ s₁ = B.piece t₀ t₁ →
        (∀ S ∈ A.I, s₁ < S → ∃ T ∈ B.I, t₁ < T ∧ A.piece s₀ S = B.piece t₀ T) ∧
        (∀ T ∈ B.I, t₁ < T → (∀ q ∈ Icc t₁ T, B.pos q ∈ H) →
          ∃ S ∈ A.I, s₁ < S ∧ A.piece s₀ S = B.piece t₀ T) := by
  by_cases hr : (b.word k x θ).ready
  swap
  · filter_upwards [ae_good hk hb hγ, ae_line_stuck hk hX hr] with ω hA hq
    obtain ⟨q, hq⟩ := hq
    intro A B s₀ s₁ t₀ t₁ h01 h01' hs1 ht0 ht1 heq
    exfalso
    have hBq : ∀ r ∈ Ioo (0 : ℝ) 1, B.pos r = value q := fun r hr' =>
      congrArg value (hq r (Ioo_subset_Icc_self hr'))
    have Bc : ContinuousOn B.pos (Icc t₀ t₁) :=
      (continuousOn_const (c := value q)).congr fun r hr' =>
        hBq r ⟨(show t₀ ∈ Ioo (0 : ℝ) 1 from ht0).1.trans_le hr'.1,
          hr'.2.trans_lt (show t₁ ∈ Ioo (0 : ℝ) 1 from ht1).2⟩
    have h1 : B.piece t₀ t₁ = arc (fun _ => value q) t₀ t₁ := by
      rw [piece_arc, arc_eq h01'.le Bc, arc_eq h01'.le continuousOn_const]
      congr 1
      refine ContinuousMap.ext fun u => ?_
      have hu : t₀ + (t₁ - t₀) * u ∈ Icc t₀ t₁ :=
        ⟨le_add_of_nonneg_right (mul_nonneg (by linarith) u.2.1),
          by nlinarith [u.2.2, u.2.1]⟩
      exact congrArg pt (hBq _ ⟨(show t₀ ∈ Ioo (0 : ℝ) 1 from ht0).1.trans_le hu.1,
        hu.2.trans_lt (show t₁ ∈ Ioo (0 : ℝ) 1 from ht1).2⟩)
    have Ac := hA.cont hs1 s₀
    obtain ⟨d, hd, -, hi⟩ := hA.loc s₁ hs1
    have hpq : max s₀ (s₁ - d) < s₁ := max_lt h01 (by linarith)
    have hconst : ∀ r ∈ Icc s₀ s₁, pt (A.pos r) = pt (value q) := by
      intro r hr'
      have h2 : A.piece s₀ s₁ = arc (fun _ => value q) t₀ t₁ := heq.trans h1
      have h3 : pt (A.pos r) ∈ (A.piece s₀ s₁).trace := by
        rw [piece_arc, arc_eq h01.le Ac]
        refine IGBlueprint.Lib.N17_2Ends.range_subset_trace_ofRaw _ ?_
        have hd' : 0 < s₁ - s₀ := sub_pos.2 h01
        refine ⟨⟨(r - s₀) / (s₁ - s₀), div_nonneg (sub_nonneg.2 hr'.1) hd'.le,
          (div_le_one hd').2 (by linarith [hr'.2])⟩, ?_⟩
        show pt (A.pos (s₀ + (s₁ - s₀) * ((r - s₀) / (s₁ - s₀)))) = pt (A.pos r)
        rw [mul_div_cancel₀ _ hd'.ne', add_sub_cancel]
      rw [h2, IGBlueprint.Lib.N34_3.trace_eq_range] at h3
      obtain ⟨u, hu⟩ := h3
      rw [← hu]
      exact IGBlueprint.Lib.N5_2Fin.run_const (q := pt (value q))
        (F := fun _ => pt (value q)) (fun _ => rfl) u u.2
    have h3 := (hconst _ ⟨le_max_left _ _, hpq.le⟩).trans
      (hconst s₁ (right_mem_Icc.2 h01.le)).symm
    exact hpq.ne (hi ⟨le_max_right _ _, by linarith⟩ ⟨by linarith, by linarith⟩
      (OnePoint.coe_injective h3))
  obtain ⟨z', hz, -⟩ := IGBlueprint.Lib.N58_1Fin.exists_dense
  have hz' : ∀ i, z' i ∈ points hWin := fun i => hz.1 ⟨i, rfl⟩
  set F : ℕ → HField → Ray := fun i => halfRay k θ b (z' i) with hF
  have hv := fun i => IGBlueprint.Lib.N43_1Fin.half_version IGBlueprint.n27_3 IGBlueprint.n28_3
    (θ := θ) hk hb (hz' i)
  have hs : ∀ i, RaySample (Background.proper hWin b.mean) (.flow k 0 0) P (z' i) θ h
      (fun ω => F i (h ω)) := by
    intro i
    have e : h =ᵐ[P] hlaw.1.mk h := hlaw.1.ae_eq_mk
    have hmap : P.map (hlaw.1.mk h) = b.law := (Measure.map_congr e.symm).trans hlaw.2
    have h1 := IGBlueprint.Lib.N28_2Fin.raySample_comp hlaw.1.measurable_mk hmap (hv i).2
    have h2 := raySample_congr (h₂ := h) e.symm h1
    have e2 : (fun ω => F i (hlaw.1.mk h ω)) =ᵐ[P] fun ω => F i (h ω) := by
      filter_upwards [e] with ω hω
      rw [← hω]
    obtain ⟨h3, h4, h5⟩ := h2
    have hU : (Background.proper hWin b.mean).U ≠ ⊤ := IGBlueprint.Lib.N25_6Fin.hWin_ne_top
    refine ⟨h3, h4.congr e2, (ite_eq_right hU).mpr ?_⟩
    have h5' := (ite_eq_right hU ▸ h5 : HasLawOn P _ _)
    have e3 : (fun ω => (F i (hlaw.1.mk h ω),
          moveField (around (Background.proper hWin b.mean).U (z' i)) (z' i)
            (θ * (Seed.flow k 0 0).σ) (h ω))) =ᵐ[P]
        fun ω => (F i (h ω), moveField (around (Background.proper hWin b.mean).U (z' i)) (z' i)
          (θ * (Seed.flow k 0 0).σ) (h ω)) := by
      filter_upwards [e2] with ω hω
      rw [hω]
    exact ⟨h5'.1.congr e3, (Measure.map_congr e3.symm).trans h5'.2⟩
  have hc := ae_of_ae_map hlaw.1 (hlaw.2.symm ▸ hcov k x θ b z' hk hb hr hz)
  filter_upwards [ae_good hk hb hγ, ae_line_data hk hb hh hX hr,
    ae_all_iff.2 fun i => ae_good hk hb (hs i),
    ae_all_iff.2 fun i => rays_no_separate P k θ z (z' i) hk b hb h hh hlaw γ
      (fun ω => F i (h ω)) hγ (hs i), hc] with ω hA hl hD hray hcω
  obtain ⟨Γ, Z, τ, hB, hcont, htop, hend, hlife, hη⟩ := hl
  intro A B s₀ s₁ t₀ t₁ h01 h01' hs1 ht0 ht1 heq
  refine follow_line (D := fun i => Passage.ray hWin (z' i) (F i (h ω)) k θ) hA hD hB hcont htop
    hend ?_ hray h01 h01' hs1 ht0 ht1 heq
  intro r u v hru huv hvZ hH
  have him : ∀ w : ℂ, w - (x : ℂ) ∈ H ↔ w ∈ H := fun w => by
    show 0 < (w - (x : ℂ)).im ↔ 0 < w.im
    simp
  have hle : ∀ t : ℝ≥0, t ≤ v → (t : ℝ≥0∞) ≤ Z := fun t ht =>
    le_trans (by exact_mod_cast ht) hvZ.le
  obtain ⟨i, s, hsm, clk, e₁, e₂, he, hsub, -, cm, cc, k1, k2, kp⟩ :=
    hcω r u v hru huv (hvZ.trans_eq hlife.symm) (by
      rintro _ ⟨t, ht, rfl⟩
      rw [hη t (hle t ht.2), him]
      exact hH t ht) univ univ_mem
  refine ⟨i, s, hsm, clk, e₁, e₂, he, hsub, cm, cc, k1, k2, fun t ht => ?_⟩
  have h1 : clk t ≤ v := by
    rw [← k2]
    exact cm.monotoneOn ht (right_mem_Icc.2 he.le) ht.2
  have h2 : (clk t).toNNReal ≤ v := Real.toNNReal_le_iff_le_coe.2 h1
  rw [kp t ht, hη _ (hle _ h2), sub_add_cancel]

end IGBlueprint.PrintedIV

#print axioms IGBlueprint.PrintedIV.rays_no_separate
#print axioms IGBlueprint.PrintedIV.ray_line_no_separate
