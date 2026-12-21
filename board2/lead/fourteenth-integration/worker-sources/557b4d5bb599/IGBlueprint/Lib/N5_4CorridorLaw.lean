import IGBlueprint.Lib.N5_4CorridorPrefixAssembly
import IGBlueprint.Lib.N5_4FieldPrefixTransfer
import IGBlueprint.Lib.N5_4Transfer

/-! The complete fixed-corridor argument from the launch graph comparison.
The field completion, countable cap exhaustion, terminal prefix equality,
and positive-probability transfer use the actual reference chord. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N5_4

theorem unforcedRight_of_launch41 {k : ℝ} (hk : flowing k) (h41 : N4_6.Launch41 k) :
    UnforcedRight k := by
  intro w hw hu J r hJ hmarks hr c hc h0 h1 T Z hT ht hZ
  obtain ⟨x,hx,hxc⟩ := h1
  obtain ⟨U,F,b,e,a,n,hUo,hUH,hb,he,heb,hFc,hFi,hFim,hFT,hF0,hFb,hF,hFH,ha,
    hFJ,hFr,hFm,hFa,hmatch,hpos,hequiv⟩ :=
    prepare_unforced_corridor_with_launch hk hw hu hJ hmarks hr hx hc h0 hxc.symm hT ht
  let I := Ioo (-e) e ∪ Ioo (b-e) (b+e)
  let O := observation I n
  let L := Icc (b-e/2) (b+e/2)
  let K := realPt '' L
  let v := Word.one .right (b/2) r
  have hv : v.ready := reference_ready (half_pos hb)
  have hO : points O ⊆ H := (observation_contacts I n).1
  have hJ₀ : 0 ∉ J := by
    intro h
    have hh := hJ.2.2.1 h
    simpa [Side.ray,Side.sign] using hh
  have hL₀ : 0 ∉ L := by
    intro h
    have hh := h.1
    linarith
  have hKc : IsCompact K := isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
  have hKn : K.Nonempty := ⟨realPt b,b,by change b-e/2 ≤ b ∧ b ≤ b+e/2; constructor <;> linarith,rfl⟩
  have hKhalf : K ⊆ closure half := by
    rintro _ ⟨y,hy,rfl⟩
    exact N1_1.pt_mem_cl (by simp)
  have hAclosed : IsClosed (pt '' innerRecord I n) :=
    ((isCompact_innerRecord I n).image OnePoint.continuous_coe).isClosed
  obtain ⟨V,hVO,hVin,hVcl,G,hGc,hGi,hGim,hG0,hG,hGH,d,hd,g,hg,hGr,hGm,hGa⟩ :=
    chart_for_reference_record (r := r) hk hb he heb n hpos
  obtain ⟨P,hP,hP₁,hP₂,hread⟩ := common_corridor_fields (O := O) hO
    hF.1 hF.2.injOn (hF.2.mapsTo.mono subset_rfl hUH) ha hequiv
  have hpre := common_corridor_prefixes hk.1 h41 hw hv hb he heb hd n
    hFc hFi hFim hF0 hF hUH hFH ha hFr hFm hFa hmatch
    hGc hGi hGim hG0 hG hGH hg hGr hGm hGa hJ₀ hFJ hVO hVin P hP₁ hP₂ hread
  have hland := positive_of_field_prefixes (T := T) (U := Z) hk.1 hw.1 hv.1 hP₁ hP₂
    hKc hKn (subset_rfl : K ⊆ realPt '' L) hKhalf hAclosed hL₀ hJ₀
    hFc hFi hF0 hFH hFT (image_subset_iff.2 hFJ) hpos hpre
  exact positive_mono (fun c hc => confinedLanding_mono subset_rfl subset_rfl subset_rfl (fun _ => trivial) hc) hland

/-- Node 5.4 from the launch graph clause of node 4.1 alone. -/
theorem n5_4_of_launch41 (k : ℝ) (w : Word) (hk : flowing k) (hw : w.ready)
    (h41 : ∀ q, flowing q → N4_6.Launch41 q)
    (s : Side) (J : Set ℝ) (r : ℝ) (hJ : OpenReading w s J r)
    (hj : Disjoint J w.marks) (hr : r ∈ Ioo (crit k) (avoid k))
    (c : Curve) (hc : Crosscut half c) (h0 : c.start = pt 0)
    (h1 : c.finish ∈ realPt '' J) (T U : Region) (hT : IsOpen T)
    (ht : c.trace ⊆ T) (hU : U ∈ 𝓝 (pt 0)) :
    Positive (chordal k w) {c | ConfinedLanding c J T U (∀ e, w.cum e 0 = 0)} :=
  n5_4_of_unforcedRight (fun q hq => unforcedRight_of_launch41 hq (h41 q hq))
    k w hk hw s J r hJ hj hr c hc h0 h1 T U hT ht hU

end IGBlueprint.Lib.N5_4
