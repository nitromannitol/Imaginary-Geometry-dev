import IGBlueprint.Lib.N59_2DiskSides
import IGBlueprint.Lib.N59_2ChartFaces
import IGBlueprint.Lib.N59_2ContinuationFace
import IGBlueprint.Lib.N59_2BoundaryArcs
import IGBlueprint.Lib.N59_2BoundarySplit
import IGBlueprint.Lib.N59_2LandingArithmetic

set_option autoImplicit false
noncomputable section
open Set Topology Metric
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu
namespace IGBlueprint.Lib.N59_2

/-- The outgoing face of a real crosscut has the exterior real interval and
all connected continuations to the pole. This chart formulation uses the
actual open disk face decomposition and its two boundary arcs. -/
theorem crosscut_direction_of_chart {C : Curve} {x : ℝ} (hx : x≠0)
    (hC : C.trace⊆closure half) (hPole : pole∉C.trace)
    {F : Sph→ℂ} (hF : ContinuousOn F (closure half)) (hi : InjOn F (closure half))
    (hFcl : F '' closure half=closedBall (0:ℂ) 1)
    (hFhalf : F '' half=ball (0:ℂ) 1)
    (hFfront : F '' (closure half\half)=sphere (0:ℂ) 1)
    {u v w : ℝ→ℂ} {a b : ℂ} (ha : a=F (realPt 0)) (hb : b=F (realPt x))
    (haS : a∈sphere (0:ℂ) 1) (hbS : b∈sphere (0:ℂ) 1)
    (hu : IsArcFrom u a b) (hv : IsArcFrom v a b) (hw : IsArcFrom w a b)
    (huv : arc u∩arc v⊆{a,b}) (hcov : arc u∪arc v=sphere 0 1) (hin : arcInt w⊆ball 0 1)
    (hFC : F '' C.trace=arc w)
    (hE : ball 0 1\arc w=jordanIn (arc u∪arc w)∪jordanIn (arc v∪arc w))
    (hdis : Disjoint (jordanIn (arc u∪arc w)) (jordanIn (arc v∪arc w)))
    (hU : ∀ z∈jordanIn (arc u∪arc w),connectedComponentIn (ball 0 1\arc w) z=jordanIn (arc u∪arc w))
    (hV : ∀ z∈jordanIn (arc v∪arc w),connectedComponentIn (ball 0 1\arc w) z=jordanIn (arc v∪arc w))
    (hcomp : ∀ A, IsComp (ball 0 1\arc w) A → A=jordanIn (arc u∪arc w) ∨ A=jordanIn (arc v∪arc w)) :
    (∀ s : Side, (∃ V, IsComp (half\C.trace) V ∧ pole∈closure V ∧
      ∃ ε>0,∀ t∈Ioo 0 ε,realPt (x+s.sign*t)∈closure V) ↔ x∈s.ray) ∧
    ∀ Y : Curve, Continuous Y.run → Y.Simple → Y.start=C.finish → Y.finish=pole →
        Y.trace⊆closure half → C.trace∩Y.trace={C.finish} →
        ∃ V, IsComp (half\C.trace) V ∧ pole∈closure V ∧ Y.trace⊆closure V := by
  let K := closure half
  let E := half\C.trace
  let B := (K\half)\{realPt 0,realPt x}
  let M := realPt '' Ioo (min 0 x) (max 0 x)
  let N := insert pole (realPt '' (Iio (min 0 x)∪Ioi (max 0 x)))
  have hB : M∪N=B := real_boundary_split hx
  have hBK : B⊆K := diff_subset.trans diff_subset
  have hMNK : M∪N⊆K := by rw [hB]; exact hBK
  have hMK : M⊆K := subset_union_left.trans hMNK
  have hNK : N⊆K := subset_union_right.trans hMNK
  have hMp : IsPreconnected (F '' M) :=
    (isPreconnected_Ioo.image realPt (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn).image _ (hF.mono hMK)
  have hNp : IsPreconnected (F '' N) := (real_exterior_preconnected _ _).image _ (hF.mono hNK)
  have hEndsF : ({realPt 0,realPt x}:Set Sph)⊆K\half := by
    intro z hz
    rcases hz with h|h
    · subst z; exact (show realPt 0∈K\half by change realPt 0∈closure half\half; rw [real_half_boundary]; exact Or.inr ⟨0,rfl⟩)
    · obtain rfl := h; exact (show realPt x∈K\half by change realPt x∈closure half\half; rw [real_half_boundary]; exact Or.inr ⟨x,rfl⟩)
  have hEnds : ({realPt 0,realPt x}:Set Sph)⊆K := hEndsF.trans diff_subset
  have hFB : F '' M∪F '' N=sphere 0 1\{a,b} := by
    rw [←image_union,hB]
    change F '' ((K\half)\{realPt 0,realPt x})=_
    rw [(hi.mono diff_subset).image_sdiff_subset hEndsF,hFfront,image_insert_eq,image_singleton,ha,hb]
  have hFE : F '' E=ball 0 1\arc w := by
    change F '' (half\C.trace)=_
    rw [←hFhalf,←hFC]
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨⟨z,hz.1,rfl⟩,?_⟩
      rintro ⟨w,hw,he⟩
      exact hz.2 ((hi (hC hw) (subset_closure hz.1) he) ▸ hw)
    · rintro ⟨⟨z,hz,rfl⟩,hn⟩
      exact ⟨z,⟨hz,fun hc => hn ⟨z,hc,rfl⟩⟩,rfl⟩
  obtain ⟨U,V,hUd,hVd,hUC,hVC,hUV,hUVc,hUVall,hcont⟩ :=
    disk_crosscut_closed_faces_of_open_faces haS hbS hu hv hw huv hcov hin hE hdis hU hV hcomp
  rw [←hFE] at hUd hVd hUVall
  obtain ⟨P,Q,hPc,hQc,hPC,hQC,hPQ,hPQI,hPQall,hcont'⟩ :=
    chart_pull_closed_faces isClosed_closure.isCompact hF hi (diff_subset.trans subset_closure) hC hUd hVd
      (hUV.trans hFcl.symm) (hFC.symm ▸ hUVc) hUVall
  have hPk : closure P⊆K := by change closure P⊆closure half; rw [←hPQ]; exact subset_union_left
  have hQk : closure Q⊆K := by change closure Q⊆closure half; rw [←hPQ]; exact subset_union_right
  have hFromU : F '' (closure P)=U∪(arc u∪arc w) := hPC.trans hUC
  have hFromV : F '' (closure Q)=V∪(arc v∪arc w) := hQC.trans hVC
  have hmemP {z : Sph} (hz : z∈K) (hz' : F z∈closure U) : z∈closure P := by
    obtain ⟨y,hy,he⟩ := hPC.symm ▸ hz'
    exact (hi (hPk hy) hz he) ▸ hy
  have hmemQ {z : Sph} (hz : z∈K) (hz' : F z∈closure V) : z∈closure Q := by
    obtain ⟨y,hy,he⟩ := hQC.symm ▸ hz'
    exact (hi (hQk hy) hz he) ▸ hy
  have hPrep {P Q : Region} (hPc : IsComp E P) (hQc : IsComp E Q)
      (hPK : closure P⊆K) (hQK : closure Q⊆K) (hPQI : closure P∩closure Q⊆C.trace)
      (hPQall : ∀ A, IsComp E A → A=P ∨ A=Q)
      (hSides : ∀ S : Region, IsPreconnected S → S⊆K\C.trace → S⊆closure P ∨ S⊆closure Q)
      (hM : M⊆closure Q) (hN : N⊆closure P) :
      (∀ s : Side, (∃ V, IsComp E V ∧ pole∈closure V ∧
      ∃ ε>0,∀ t∈Ioo 0 ε,realPt (x+s.sign*t)∈closure V) ↔ x∈s.ray) ∧
      ∀ Y : Curve, Continuous Y.run → Y.Simple → Y.start=C.finish → Y.finish=pole →
        Y.trace⊆K → C.trace∩Y.trace={C.finish} →
        ∃ V, IsComp E V ∧ pole∈closure V ∧ Y.trace⊆closure V := by
    have hp : pole∈closure P := hN (mem_insert _ _)
    have hnq : pole∉closure Q := fun h => hPole (hPQI ⟨hp,h⟩)
    refine ⟨?_,fun Y hYc hY h0 h1 hhalf hjoin => ⟨P,hPc,hp,
      continuation_face hSides hPQI hPole hp hYc hY h0 h1 hhalf hjoin⟩⟩
    intro s
    constructor
    · rintro ⟨V,hV,hVp,ε,hε,hread⟩
      have hv : V=P := (hPQall _ hV).resolve_right (fun h => hnq (h ▸ hVp))
      by_contra hs
      let t := (min ε |x|)/2
      have hxt : 0 < |x| := abs_pos.2 hx
      have ht : t∈Ioo 0 (min ε |x|) := ⟨half_pos (lt_min hε hxt),half_lt_self (lt_min hε hxt)⟩
      have hpr := hread t ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩
      have hm := (landing_side_real_interval hx ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩ s).2 hs
      have hqr := hM ⟨_,hm,rfl⟩
      have hcut := hPQI ⟨hv ▸ hpr,hqr⟩
      have hbound : realPt (x+s.sign*t)∈B := hB ▸ Or.inl ⟨_,hm,rfl⟩
      have hn := hbound.2
      -- The boundary points away from the two endpoints do not belong to the crosscut.
      exact (by
        have hfront : F (realPt (x+s.sign*t))∈sphere (0:ℂ) 1 := by
          rw [←hFfront]; exact ⟨_,hbound.1,rfl⟩
        have ha' : F (realPt (x+s.sign*t))∈arc w := hFC ▸ mem_image_of_mem F hcut
        rcases hw.mem_arc ha' with h|h|h
        · exact (Set.disjoint_left.1 sphere_disjoint_ball hfront (hin h)).elim
        · exact hn (Or.inl (hi (hBK hbound) (hEnds (Or.inl rfl)) (h.trans ha)))
        · exact hn (Or.inr (hi (hBK hbound) (hEnds (Or.inr rfl)) (h.trans hb))))
    · intro hs
      refine ⟨P,hPc,hp,|x|,abs_pos.2 hx,fun t ht => ?_⟩
      have h := (landing_side_real_interval hx ht s).1 hs
      exact hN (Or.inr ⟨_,h,rfl⟩)
  rcases boundary_arc_partition hu hv huv hcov hMp hNp hFB with h|h
  · exact hPrep hQc hPc hQk hPk (by rw [inter_comm]; exact hPQI)
      (fun A hA => (hPQall A hA).symm) (fun S hS hSS => (hcont' S hS hSS).symm)
      (fun z hz => hmemP (hMK hz) (hUC.symm ▸ Or.inr (Or.inl (h.1 ⟨z,hz,rfl⟩))))
      (fun z hz => hmemQ (hNK hz) (hVC.symm ▸ Or.inr (Or.inl (h.2 ⟨z,hz,rfl⟩))))
  · exact hPrep hPc hQc hPk hQk hPQI hPQall hcont'
      (fun z hz => hmemQ (hMK hz) (hVC.symm ▸ Or.inr (Or.inl (h.1 ⟨z,hz,rfl⟩))))
      (fun z hz => hmemP (hNK hz) (hUC.symm ▸ Or.inr (Or.inl (h.2 ⟨z,hz,rfl⟩))))

end IGBlueprint.Lib.N59_2
