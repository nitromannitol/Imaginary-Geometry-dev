import IGBlueprint.Lib.N62_4FarCutoff
import IGBlueprint.Lib.N62_4LatePocketLeft
import IGBlueprint.Lib.N62_4PocketSector

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N62_4
open N4_5B N4_5D InteractingSLE.WangWu

/-- A sufficiently late genuine root from an unbounded overshot list has a
pocket beyond the prescribed radius, and the entire subsequent holder arc
stays beyond that radius. -/
theorem exists_far_pockets {c : Curve} (hc : N4_5I.Good c) (s : Side) (xs : ℕ→ℝ)
    (R : ℝ) (hR : 0<R) (hov : ∀ n, xs n∈s.ray → R < |xs n| → SideOvershot s c (xs n)) :
    ∃ M : ℝ, R≤M ∧ ∀ n, xs n∈s.ray → M < |xs n| → ∃ p : Pocket,
      p.ofChord c ∧ p.side=s ∧ realPt (xs n)∈p.base ∧ p.last<1 ∧
      (∀ z∈p.base,R < |(value z).re|) ∧
      (∀ r∈Ico p.first 1,R<‖value (c.run r)‖) ∧
      Disjoint (closure (onSphere p.dom)) (pt '' closedBall (0:ℂ) R) := by
  obtain ⟨T,hT,L,hEarly,hTail⟩ := exists_far_tail_clock hc (R+1)
  let M₀ := max (R+1) L
  by_cases hb : ∃ M : ℝ,∀ n,xs n∈s.ray → |xs n|≤M
  · obtain ⟨M,hM⟩ := hb
    exact ⟨max R M,le_max_left _ _,fun n hn hfar=>((hM n hn).not_gt ((le_max_right _ _).trans_lt hfar)).elim⟩
  push_neg at hb
  obtain ⟨i,hi,hif⟩ := hb M₀
  have hRi : R < |xs i| := (show R<M₀ from by dsimp [M₀]; linarith [le_max_left (R+1) L]).trans hif
  have hx := hov i hi hRi
  have hrec : ∃ y : ℝ,y∈s.ray ∧ |xs i| < |y| ∧ realPt y∈c.trace := by
    cases s with
    | right =>
      obtain ⟨y,hy,hyc⟩ := hx.2
      have hxi : 0<xs i := by simpa [Side.ray,Side.sign] using hi
      have hy0 := hxi.trans hy
      exact ⟨y,by simpa [Side.ray,Side.sign] using hy0,by simpa [abs_of_pos hxi,abs_of_pos hy0] using hy,hyc⟩
    | left =>
      obtain ⟨y,hy,hyc⟩ := hx.2
      have hxi : xs i<0 := by simpa [Side.ray,Side.sign] using hi
      have hy0 : 0<y := by linarith
      refine ⟨-y,by simpa [Side.ray,Side.sign] using hy0,by rw [abs_of_neg hxi,abs_neg,abs_of_pos hy0]; exact hy,?_⟩
      obtain ⟨t,ht,he⟩ := hyc
      refine ⟨t,ht,?_⟩
      apply N15_3S.mirror_injective
      have he' : mirror (c.run t)=realPt y := by rw [←N1_3.run_cmap N1_1.iso_mirror c t]; exact he
      rw [he',N15_3S.mirror_realPt]
  obtain ⟨y,hy,hyabs,hyc⟩ := hrec
  obtain ⟨t,ht,hty⟩ := hyc
  have htyabs : M₀ < |y| := hif.trans hyabs
  have htT : T<t := by
    by_contra! h
    have he := hEarly t ⟨ht.1,h⟩
    rw [hty] at he
    have he' : |y|≤L := by simpa [realPt,N4_1.value_pt,Complex.norm_real,Real.norm_eq_abs] using he
    exact htyabs.not_ge (he'.trans (le_max_right _ _))
  refine ⟨|y|,(hRi.trans hyabs).le,fun n hn hfar=>?_⟩
  have hRn : R < |xs n| := (hRi.trans hyabs).trans hfar
  have hOvershot := hov n hn hRn
  have hpocket : ∃ p : Pocket,p.ofChord c ∧ p.side=s ∧ realPt (xs n)∈p.base ∧
      t≤p.first ∧ p.last<1 ∧ (∀ z∈p.base,|y| < |(value z).re|) ∧
      ∃ a b,Exc c p.first p.last a b ∧ abs y ≤ s.sign * a ∧ abs y < s.sign * b ∧
        points p.dom=jordanIn (J c p.first p.last a b) := by
    cases s with
    | right =>
      have hy0 : 0<y := by simpa [Side.ray,Side.sign] using hy
      have hx0 : 0<xs n := by simpa [Side.ray,Side.sign] using hn
      have hyx : y<xs n := by simpa [abs_of_pos hy0,abs_of_pos hx0] using hfar
      obtain ⟨p,hp,hs,hb,htp,hpl,hbase,a,b,he,hya,hab,hdom⟩ := right_late_pocket hc hy0 hyx hty ht hOvershot
      refine ⟨p,hp,hs,hb,htp,hpl,?_,a,b,he,?_,?_,hdom⟩
      · intro z hz
        have h := hbase z hz
        rw [abs_of_pos hy0,abs_of_pos (hy0.trans h)]
        exact h
      · simpa [Side.sign,abs_of_pos hy0] using hya
      · simpa [Side.sign,abs_of_pos hy0] using hya.trans_lt hab
    | left =>
      have hy0 : y<0 := by simpa [Side.ray,Side.sign] using hy
      have hx0 : xs n<0 := by simpa [Side.ray,Side.sign] using hn
      have hyx : xs n<y := by rw [abs_of_neg hy0,abs_of_neg hx0] at hfar; linarith
      obtain ⟨p,hp,hs,hb,htp,hpl,hbase,a,b,he,hya,hab,hdom⟩ := left_late_pocket hc hy0 hyx hty ht hOvershot
      refine ⟨p,hp,hs,hb,htp,hpl,?_,a,b,he,?_,?_,hdom⟩
      · intro z hz
        have h := hbase z hz
        rw [abs_of_neg hy0,abs_of_neg (h.trans hy0)]
        linarith
      · simp [Side.sign,abs_of_neg hy0]; linarith
      · simp [Side.sign,abs_of_neg hy0]; linarith
  obtain ⟨p,hp,hs,hb,htp,hpl,hbase,a,b,he,hya,hyb,hdom⟩ := hpocket
  have hY : R+1 < |y| := (le_max_left _ _).trans_lt htyabs
  have hfar : ∀ r∈Icc p.first p.last,R+1<‖value (c.run r)‖ := fun r hr=>
    hTail r ⟨(htT.le.trans htp).trans hr.1,hr.2.trans_lt hpl⟩
  have hpFar := excursion_pocket_far he (by linarith : 0<R+1) s (hY.trans_le hya) (hY.trans hyb) hfar hp hdom
  refine ⟨p,hp,hs,hb,hpl,fun z hz=>(by linarith : R < |y|).trans (hbase z hz),
    fun r hr=>(by linarith : R<R+1).trans (hTail r ⟨(htT.le.trans htp).trans hr.1,hr.2⟩),?_⟩
  have hclosed : IsClosed ((pt '' ball (0:ℂ) (R+1))ᶜ) := (N6_3Nest.isOpen_pt_image isOpen_ball).isClosed_compl
  have hsub : onSphere p.dom⊆(pt '' ball (0:ℂ) (R+1))ᶜ := by
    rintro _ ⟨z,hz,rfl⟩ ⟨u,hu,heq⟩
    have he := OnePoint.coe_injective heq
    exact (hpFar z hz).not_ge (by have h := (mem_ball_zero_iff.mp hu).le; rwa [he] at h)
  have hcl := closure_minimal hsub hclosed
  exact disjoint_left.2 fun z hz hb => hcl hz (by
    obtain ⟨u,hu,rfl⟩ := hb
    exact ⟨u,Metric.closedBall_subset_ball (by linarith : R<R+1) hu,rfl⟩)

end IGBlueprint.Lib.N62_4
