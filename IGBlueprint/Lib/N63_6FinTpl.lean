import IGBlueprint.Lib.N63_6FinTpk
import IGBlueprint.Lib.N60_4FinSuf

/-!
# Node 63.6: the seams of two matching landings

`line_map`: a segment read in two parametrizations. `seam_at`: in common charts the seam of the second landing gives a seam of the first.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N63_6Fin

local notation "I" => unitInterval

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (Hc hf ext)
open IGBlueprint.Lib.N62_7Fin (Slit)

/-- The end of a curve goes to the end of the image. -/
theorem suffix_im {X Y : Curve} {f : SphereMap} (hf : ContinuousOn f Y.trace) (hi : InjOn f Y.trace) (h : X.suffixOf Y) :
    (X.map f).suffixOf (Y.map f) := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨τ, hτ⟩ := N47_2Fin.exists_seen (c := Y) (Φ := f) hf hi
  refine ⟨τ p, hτ.mem hp, ?_⟩
  have := hτ.part hp ⟨zero_le_one, le_rfl⟩ hp.2
  rwa [hτ.one] at this

theorem line_pt {x y : ℝ} (t : I) : x + t * (y - x) ∈ uIcc x y := by
  rcases le_total x y with h | h
  · rw [uIcc_of_le h]; constructor <;> nlinarith [t.2.1, t.2.2]
  · rw [uIcc_of_ge h]; constructor <;> nlinarith [t.2.1, t.2.2]

/-- The segment. -/
def lnr (x y : ℝ) : RawCurve := ⟨fun t => realPt (x + t * (y - x)), by
  exact OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))⟩

theorem line_raw (x y : ℝ) : linePiece x y = Curve.ofRaw (lnr x y) := N17_2Chart.ofFun_eq fun _ => rfl

theorem seg_cpt (x y : ℝ) : IsCompact (realPt '' uIcc x y) :=
  isCompact_uIcc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)

theorem line_sub (x y : ℝ) : (linePiece x y).trace ⊆ realPt '' uIcc x y := (N62_7Fin.Slit.line_trace x y).subset

/-- **A segment in two parametrizations.** -/
theorem line_map {Φ Ψ : SphereMap} {n : ℝ → ℝ} {P σ x y : ℝ} (hxy : x ≠ y) (hn : StrictMonoOn n (uIcc x y)) (hc : ContinuousOn n (uIcc x y))
    (hΦ : ContinuousOn Φ (realPt '' uIcc x y)) (hΨ : ContinuousOn Ψ (realPt '' uIcc (P + σ * n x) (P + σ * n y)))
    (he : ∀ u ∈ uIcc x y, Φ (realPt u) = Ψ (realPt (P + σ * n u))) :
    (linePiece x y).map Φ = (linePiece (P + σ * n x) (P + σ * n y)).map Ψ := by
  rw [line_raw, line_raw, N17_2Chart.map_ofRaw (seg_cpt x y) (fun u => ⟨_, line_pt u, rfl⟩) hΦ,
    N17_2Chart.map_ofRaw (seg_cpt _ _) (fun u => ⟨_, line_pt u, rfl⟩) hΨ]
  have hx : x ∈ uIcc x y := left_mem_uIcc
  have hy : y ∈ uIcc x y := right_mem_uIcc
  have hd : n y - n x ≠ 0 := sub_ne_zero.2 fun h => hxy (hn.injOn hx hy h.symm)
  have hmem : ∀ u : I, x + u * (y - x) ∈ uIcc x y := line_pt
  let f : I → ℝ := fun u => (n (x + u * (y - x)) - n x) / (n y - n x)
  have hfm : Monotone f := fun u v huv => by
    have huv' : (u:ℝ) ≤ v := huv
    rcases lt_or_gt_of_ne hxy with h | h
    · have h1 : 0 < n y - n x := sub_pos.2 (hn hx hy h)
      refine (div_le_div_iff_of_pos_right h1).2 (sub_le_sub_right (hn.monotoneOn (hmem u) (hmem v) ?_) _)
      nlinarith
    · have h1 : n y - n x < 0 := sub_neg.2 (hn hy hx h)
      refine (div_le_div_right_of_neg h1).2 (sub_le_sub_right (hn.monotoneOn (hmem v) (hmem u) ?_) _)
      nlinarith
  have h0 : f 0 = 0 := by simp [f]
  have h1 : f 1 = 1 := by
    show (n (x + ((1:I):ℝ) * (y - x)) - n x) / (n y - n x) = 1
    rw [Icc.coe_one, show x + 1 * (y - x) = y by ring, div_self hd]
  have hfc : Continuous f := by
    refine Continuous.div_const (Continuous.sub ?_ continuous_const) _
    exact hc.comp_continuous (by fun_prop) hmem
  refine N6_3.ofRaw_comp_mono (ψ := fun u => ⟨f u, by rw [← h0]; exact hfm u.2.1, by rw [← h1]; exact hfm u.2.2⟩) (hfc.subtype_mk _) (fun u v h => hfm h)
    (Subtype.ext h0) (Subtype.ext h1) fun u => ?_
  show Φ (realPt (x + u * (y - x))) = Ψ (realPt (P + σ * n x + f u * (P + σ * n y - (P + σ * n x))))
  rw [he _ (hmem u)]
  congr 2
  show _ = P + σ * n x + (n (x + u * (y - x)) - n x) / (n y - n x) * _
  field_simp
  ring

/-- A slit from its corner. -/
theorem aplace {a : Arrival} {z : ℂ} {x : ℝ} {p : ℝ} (S : Slit a.stem z x a.port p) (s : Side) {v : ℂ} (hv : v ∈ Hc) :
    a.place s (pt v) = pt (sg s (fs a.stem s (a.port s) v)) := by
  show a.stem.hydroChart (translate (a.port s) (s.toRight (pt v))) = _
  rw [toRight_pt, show translate (a.port s) (pt (sg s v)) = pt ((a.port s:ℂ) + sg s v) from congrArg pt (add_comm _ _),
    S.f_pt (by rw [arg_mem_iff]; exact hv)]
  unfold fs; rw [sg_sg]

theorem place_line {a : Arrival} (s : Side) (y : ℝ) : a.place s (realPt y) = a.stem.hydroChart (realPt (a.port s + s.sign * y)) := by
  show a.stem.hydroChart (translate (a.port s) (s.toRight (pt y))) = _
  rw [toRight_pt, sg_real]
  exact congrArg (fun w : ℂ => a.stem.hydroChart (pt w)) (by push_cast; ring)

end IGBlueprint.Lib.N63_6Fin
