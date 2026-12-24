import IGBlueprint.Lib.N11_4SdpSid
import IGBlueprint.Lib.N11_4SdpBox
import IGBlueprint.Lib.N11_4WlkFlk
import IGBlueprint.Lib.N11_4RdlMid

/-!
# Node 11.4, the departure of a walk: the tails of a middle miss a connected set from the box to the center

`mid_hold`: up to `14L` a middle of the test lies in the closed set `wP`. `mid_split`: a middle is its two tails and its record.
`link`: a connected set which joins the box of the shield to a point below the line, off the tails of every middle of the test.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N11_4Sdp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdl IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sdj

local notation "I" => unitInterval

/-! ### One junction -/

section
variable {J : Junction}

/-- **Up to `14L` a middle lies in the set `wP`.** -/
theorem mid_hold (hJ : J.OK) {D h : ℝ} {t : Side} {x : Curve} (hx : J.flankOK (some J.midPiece) t D h x) {z : Sph} (hz : z ∈ x.trace)
    (hn : zm J.e (J.deep D) z ∈ J.e.near (-(14 * J.L))) : zm J.e (J.deep D) z ∈ N11_4Wlk.wP J := by
  have hL := hJ.pos
  obtain ⟨l0, l1⟩ := N11_4Rfl.lag_mem hJ
  obtain ⟨⟨u1, u2, u3⟩, h2⟩ := hx
  have e1 := N11_4ProtectedStroke.zoom_cancel_neg J.e (D + J.midPiece.off) x
  have u1' : halfChord x := e1 ▸ N6_5.halfChord_map_dilation u1 (Real.exp_pos _)
  have u2' : x.Simple := e1 ▸ N11_4ProtectedStroke.simple_zoom J.e _ u2
  have hB := hJ.models.midBox J.i
  obtain ⟨σ, T, P⟩ := N11_4Wlk.flankPath_of hJ.pos (hB.box ▸ hB.valid.1) (hJ.models.midThrough J.i).1
    (fun y hy => ((hJ.central.midCompact J.i).2 y hy).2.2.2.2.1) u1' u2' u3 h2
  have hsI : σ ∈ I := ⟨P.s_mem.1, P.s_mem.2.trans P.t_mem.2⟩
  obtain ⟨u, hu, eu⟩ := on_pth J.e (D + J.midPiece.off) x hz
  have es : N11_4Rdg.shiftH J (zm J.e (J.deep D) z) = N11_4Rdn.pth J.e (D + J.midPiece.off) x.run u := by
    rw [eu]; exact N11_4Rfl.shift_zm J D z
  refine Or.inr ⟨⟨_, P.arc⟩, ?_⟩
  rw [es]
  rcases le_total u σ with k | k
  · obtain ⟨i, hi, h3⟩ := P.tube u ⟨hu.1, k⟩
    refine Or.inl ?_
    by_cases h4 : i + 1 < (J.A.mid J.i).broad.n
    · exact Or.inl (mem_biUnion h4 (subset_closure h3))
    · have h5 : i = (J.A.mid J.i).broad.n - 1 := by omega
      have h6 := (hJ.models.midThrough J.i).1.ends.2.2.1 ⟨h5 ▸ h3, P.half u hu⟩
      rw [show ((8 : ℝ) - 1) * J.L = 7 * J.L by ring] at h6
      exact Or.inr (subset_closure h6)
  · have h1 : N11_4Rdn.pth J.e (D + J.midPiece.off) x.run u ∈ J.e.near (-(15 * J.L)) := by
      rw [← es]; exact (N11_4Rfl.shift_near J _ _).2 (N11_4Rdn.near_mono (by linarith) hn)
    have huT : u ≤ T := by
      by_contra k'
      exact P.far u ⟨(not_le.1 k').le, hu.2⟩ h1
    exact Or.inr ⟨⟨_, P.arc, (N11_4Rdn.seg_mem P.cont hsI P.t_mem P.s_mem.2).2 ⟨u, ⟨k, huT⟩, rfl⟩⟩, subset_closure h1⟩

theorem area_pre {B : EndBox} (hB : B.valid) : IsPreconnected B.area := by
  have hc : Convex ℝ EndBox.frame := by
    have e : EndBox.frame = {z : ℂ | z.re ∈ Icc (-4) 5} ∩ {z : ℂ | z.im ∈ Icc (-4) 4} := by
      ext z; exact and_congr_right fun _ => abs_le
    rw [e]
    exact ((convex_Icc (-4 : ℝ) 5).is_linear_preimage Complex.reLm.isLinear).inter ((convex_Icc (-4 : ℝ) 4).is_linear_preimage Complex.imLm.isLinear)
  exact hc.isPreconnected.image _ hB.1

theorem l_not_near {e : End} {h ρ : ℝ} (hρ : 0 ≤ h + ρ) : zm e h low_l ∉ e.near ρ := fun k => by
  have k1 : low_l ∈ e.near (h + ρ) := (zoom_mem_near e h ρ low_l).1 k
  exact l_far e (low_mono (neg_nonpos.2 hρ) k1)

/-- **The link** from the box of the shield to the center, in the coordinates of the box. -/
theorem link (hJ : J.OK) {s : Side} (hs : J.allows (.walk s)) (hU : ∃ c, Uses (J.A.edge J.h s) J.e c) :
    ∃ K : Set Sph, IsPreconnected K ∧ (J.A.edge J.h s).B.area ⊆ K ∧ (J.e.near (-(5 * J.L)))ᶜ ⊆ K ∧
      ∀ q ∈ K, q ∈ J.e.near (-(5 * J.L)) → q ∉ N11_4Wlk.wP J := by
  have hL := hJ.pos
  obtain ⟨c, hc⟩ := hU
  obtain ⟨hy, -, γ, W⟩ := N11_4Wlk.walk_way hJ hs hc
  have seat := N11_4Wlk.walk_seat hJ hs hy
  have hB : (J.A.edge J.h s).B.valid := (hJ.valid.2.1 J.h s hs).1
  have g0 : γ.start ∈ (J.A.edge J.h s).B.v := W.start
  have g1 : γ.finish ∉ J.e.near (-(12 * J.L)) := W.far
  have cγ : IsPreconnected γ.trace := isPreconnected_Icc.image _ (N11_3Fin.run_cont γ)
  have s0 : γ.start ∈ γ.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have s1 : γ.finish ∈ γ.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have k1 : IsPreconnected ((J.A.edge J.h s).B.area ∪ γ.trace) := (area_pre hB).union _ (image_mono (sep_subset _ _) g0) s0 cγ
  have k2 := IsPreconnected.union γ.finish (show γ.finish ∈ (J.A.edge J.h s).B.area ∪ γ.trace from Or.inr s1) (show γ.finish ∈ (J.e.near (-(5 * J.L)))ᶜ from N11_4Rfl.not_near_mono (by linarith) g1) k1
    (N11_4FrD.far_conn J.e _).isPreconnected
  refine ⟨_, k2, fun q h => Or.inl (Or.inl h), fun q h => Or.inr h, ?_⟩
  rintro q ((h | h) | h) hn hP
  · have := disjoint_left.1 seat.area hP
    exact this ((N11_4Wlk.shield_area hJ hs).symm ▸ h)
  · exact disjoint_left.1 W.off hP h
  · exact h hn

end

/-! ### The tails and the record of a middle -/

variable {A : Scheme} {Φ : Strand A} {x x' : Curve} {Dm : ℝ}

/-- The cuts of the middle. -/
abbrev mc (Φ : Strand A) : PairOfCuts := Φ.C.mCut Φ.L Φ.D false

theorem mid_last (H : Geo Φ) (hD : 40 * Φ.L < Φ.D) (hx : x ∈ Φ.mids false) (e : End) :
    ∃ θ, LastIn (e.outward x) (mc Φ e) θ ∧ ∀ u ∈ Icc 0 θ, low 0 (turned e x u) := by
  have L0 := H.pos
  have v : (Φ.C.label false e).valid e Φ.L 8 true := (H.val e).1 _
  have hLd : Φ.L < Φ.C.height Φ.L Φ.D false e := by
    have := height_ge Φ.C L0 Φ.D false e
    linarith
  exact gate_cut v.1 v.2.2.2.2.2.1 hLd hx.1.2.1 hx.1.1 (hx.2 e)

theorem mid_split (H : Geo Φ) (hD : 40 * Φ.L < Φ.D) (hx : x ∈ Φ.mids false) : Split x (mc Φ) := by
  choose θ hθ using mid_last H hD hx
  exact split_of hx.1.2.1 hx.1.1 (fun e => (hθ e).1) fun e => (hθ e).2

/-- At a boxed end a tail stays within `5L` of the box of the shield. -/
theorem tail_near (S : AtBox Φ Dm) (hD : 40 * Φ.L < Φ.D) (hx : x ∈ Φ.mids false) {z : Sph} (hz : z ∈ (x.ends (mc Φ) Φ.a).trace) :
    zm Φ.J₀.e (Φ.J₀.deep Φ.D₀) z ∈ Φ.J₀.e.near (-(5 * Φ.J₀.L)) := by
  have hJ := S.based.ok
  have hL := hJ.pos
  obtain ⟨l0, l1⟩ := N11_4Rfl.lag_mem hJ
  obtain ⟨θ, hθ, -⟩ := mid_last S.geo hD hx Φ.a
  rw [ends_trace hx.1.2.1 hx.1.1 hθ] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  have hf := hx.2 Φ.a
  have hθ' : LastIn (Φ.a.outward x) ((Φ.C.label false Φ.a).gate Φ.a (Φ.C.height Φ.L Φ.D false Φ.a)) θ := hθ
  rw [S.ok.tied₀.label, S.ok.tied₀.height, ← S.based.at_] at hf hθ'
  have hB := hJ.models.midBox Φ.J₀.i
  have hv : (Φ.J₀.A.mid Φ.J₀.i).B.valid := hB.box ▸ hB.valid.1
  have m := end_toV hv hx.1.2.1 hx.1.1 hf hθ' hu
  have h1 : zm Φ.J₀.e (Φ.D₀ + Φ.J₀.a * Φ.J₀.L) ((Φ.J₀.e.outward x).run u) ∈ Φ.J₀.e.near (-(4 * Φ.J₀.L)) := by
    refine N11_4Rdn.follows_near (hJ.models.midThrough Φ.J₀.i).1.banks hf.2.2 ?_ ?_
    · rw [N14_1.trace_rev_eq]
      intro p hp
      have h1 : p ∈ (Φ.J₀.e.outward (zoomEnd Φ.J₀.e (Φ.D₀ + Φ.J₀.a * Φ.J₀.L) x)).trace := by
        obtain ⟨σ, hσ, e1, -⟩ := box_split hv (Φ.J₀.e.outward (zoomEnd Φ.J₀.e (Φ.D₀ + Φ.J₀.a * Φ.J₀.L) x))
        rw [e1] at hp
        obtain ⟨v, hv, rfl⟩ := hp
        exact mem_image_of_mem _ ⟨hv.1, hv.2.trans hσ.2⟩
      rw [R11w.Rdm.outward_trace] at h1
      exact (N11_4.half_zoom hx.1.1 _ _).2.2 h1
    · rw [N14_1.trace_rev_eq]; exact m
  rw [← S.based.at_]
  refine (N11_4Rdn.near_mono ?_ ((N11_4Rfl.shift_near Φ.J₀ _ (-(4 * Φ.J₀.L))).1 ((N11_4Rfl.shift_zm Φ.J₀ Φ.D₀ _).symm ▸ h1)))
  linarith

end IGBlueprint.Lib.N11_4Sdp
