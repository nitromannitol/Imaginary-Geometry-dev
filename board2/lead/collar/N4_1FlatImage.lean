import IGBlueprint.Lib.N4_1FlatL

/-! A flat launch chart contains a genuine half-ball on the image side
of any buffered real contact. This will allow the real retargeting
anchor to be placed outside the observed path. -/
set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

theorem flat_image_halfball {O Ob : Window} {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (points O))
    (hfH : MapsTo f (points O) H) (hflat : FlatAt O Ob f)
    {x : ℝ} (hx : (x : ℂ) ∈ closure (points Ob)) :
    ∃ ε > 0, f x = ((f x).re : ℂ) ∧ ball (f x) ε ∩ H ⊆ f '' points O := by
  obtain ⟨δ,hδ,hsub,hc,hr,hinj⟩ := hflat x hx
  have hxb : (x : ℂ) ∈ ball (x : ℂ) δ := mem_ball_self hδ
  have hup : ∀ z ∈ ball (x : ℂ) δ, 0 < z.im → 0 < (f z).im :=
    fun z hz hzi => hfH (hsub ⟨hz,hzi⟩)
  obtain ⟨G,hG,hGf,hGc⟩ := reflection_conj f x δ hδ hc
    (hd.mono fun z hz => hsub ⟨hz.1,hz.2⟩) hr
  have hGi := injOn_reflection hup hr hinj hGf hGc
  have hopen := QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball hG hGi
  have hx0 : (x : ℂ).im = 0 := ofReal_im x
  have hreal : f x = ((f x).re : ℂ) :=
    Complex.ext (by simp) (by simp [hr _ hxb hx0])
  have hmem : f x ∈ G '' ball (x : ℂ) δ :=
    ⟨x,hxb,hGf x hxb hx0.ge⟩
  obtain ⟨ε,hε,hεsub⟩ := Metric.isOpen_iff.1 hopen _ hmem
  refine ⟨ε,hε,hreal,?_⟩
  rintro y ⟨hy,hyH⟩
  obtain ⟨z,hz,rfl⟩ := hεsub hy
  have hpos : 0 < (G z).im := hyH
  rcases lt_trichotomy z.im 0 with hneg|hzero|hplus
  · exact absurd hpos (not_lt.2 (im_neg_of_lower hup hGc hz hneg).le)
  · rw [hGf z hz hzero.ge,hr z hz hzero] at hpos
    exact absurd hpos (lt_irrefl 0)
  · exact ⟨z,hsub ⟨hz,hplus⟩,(hGf z hz hplus.le).symm⟩

theorem launch_image_halfball {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x : ℝ} (hx : (x : ℂ) ∈ closure (points N.middle.inside)) :
    ∃ ε > 0, localCoord A.embed x = (A.wall x : ℂ) ∧
      ball (A.wall x : ℂ) ε ∩ H ⊆ localCoord A.embed '' points N.outer.inside := by
  obtain ⟨ε,hε,hreal,hball⟩ := flat_image_halfball
    (show DifferentiableOn ℂ (localCoord A.embed) (points N.outer.inside) from hA.2.2.2.2.2.2.1)
    (fun z hz => (embed_pt hA hz).2) (flatAt_launch hN hA) hx
  have he : localCoord A.embed x = (A.wall x : ℂ) := hreal
  exact ⟨ε,hε,he,he ▸ hball⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.flat_image_halfball
#print axioms IGBlueprint.Lib.N4_1.launch_image_halfball
