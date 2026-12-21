import IGBlueprint.Lib.N27_5GateBound
import InteractingSLE.Foundations.Loewner.ConformalImageReflect

/-! A countable family of buffered connected common-chart windows
with two real contacts. Each shape consists of two small launch
half-disks and a connected interior region with positive clearance
from the rest of the real boundary. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric Complex
open scoped Real Classical

namespace IGBlueprint.Lib.N27_5CorridorShape

def cap (x r : ℝ) : Set ℂ := ball (x:ℂ) r∩H

def core (d N : ℝ) : Set ℂ := ball 0 N∩{z : ℂ | d<z.im}

def shape (r d N : ℝ) : Set ℂ := (cap 0 r∪core d N)∪cap 1 r

theorem isOpen_cap (x r : ℝ) : IsOpen (cap x r) :=
  isOpen_ball.inter QuantumZipper.isOpen_H

theorem isOpen_core (d N : ℝ) : IsOpen (core d N) :=
  isOpen_ball.inter (isOpen_lt continuous_const continuous_im)

theorem isOpen_shape (r d N : ℝ) : IsOpen (shape r d N) :=
  ((isOpen_cap _ _).union (isOpen_core _ _)).union (isOpen_cap _ _)

theorem shape_subset_H {r d N : ℝ} (hd : 0<d) : shape r d N⊆H := by
  rintro z ((hz|hz)|hz)
  · exact hz.2
  · exact hd.trans hz.2
  · exact hz.2

/-- The two launch half-disks meet the central connected region.
This works uniformly for the entire countable family. -/
theorem shape_region {r d N : ℝ} (hr : 0<r) (hr1 : r<1)
    (hd : 0<d) (hdr : d<r/2) (hN : 2≤N) : IsRegion (shape r d N) := by
  let w₀ : ℂ := (r/2:ℝ)*I
  let w₁ : ℂ := 1+w₀
  have hI : 0<w₀.im := by simp [w₀,show 0<r/2 by positivity]
  have hIw : w₀.im=r/2 := by simp [w₀]
  have hNw : ‖w₀‖=r/2 := by
    simp [w₀,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (show 0<r/2 by positivity)]
  have h0 : w₀∈cap 0 r := by
    refine ⟨?_,hI⟩
    rw [ofReal_zero,mem_ball_zero_iff,hNw]
    linarith
  have h1 : w₁∈cap 1 r := by
    refine ⟨?_,?_⟩
    · rw [ofReal_one,mem_ball,dist_eq_norm,show w₁-1=w₀ by unfold w₁;ring,hNw]
      linarith
    · change 0<(1+w₀).im
      simpa using hI
  have h0core : w₀∈core d N := by
    refine ⟨?_,?_⟩
    · rw [mem_ball_zero_iff,hNw]
      linarith
    · change d<w₀.im
      rw [hIw];exact hdr
  have h1core : w₁∈core d N := by
    refine ⟨?_,?_⟩
    · rw [mem_ball_zero_iff]
      have h := norm_add_le (1:ℂ) w₀
      rw [norm_one,hNw] at h
      unfold w₁
      linarith
    · change d<(1+w₀).im
      simpa [hIw] using hdr
  have hC₀ : IsConnected (cap 0 r) :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isConnected ⟨w₀,h0⟩
  have hC₁ : IsConnected (cap 1 r) :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isConnected ⟨w₁,h1⟩
  have hCore : IsConnected (core d N) :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt d)).isConnected ⟨w₀,h0core⟩
  exact ⟨isOpen_shape _ _ _,(hC₀.union ⟨w₀,h0,h0core⟩ hCore).union
    ⟨w₁,Or.inr h1core,h1⟩ hC₁⟩

/-- The closure of the observation is contained in the closed
union of its three geometric pieces. The central piece has
strictly positive clearance from the real line. -/
theorem closure_shape_subset (r d N : ℝ) :
    closure (shape r d N)⊆
      (closedBall (0:ℂ) r∪(closedBall (0:ℂ) N∩{z : ℂ | d≤z.im}))∪closedBall (1:ℂ) r := by
  refine closure_minimal ?_ ((isClosed_closedBall.union
    (isClosed_closedBall.inter (isClosed_le continuous_const continuous_im))).union isClosed_closedBall)
  rintro z ((hz|hz)|hz)
  · exact Or.inl (Or.inl (ball_subset_closedBall hz.1))
  · exact Or.inl (Or.inr ⟨ball_subset_closedBall hz.1,hz.2.le⟩)
  · exact Or.inr (ball_subset_closedBall hz.1)

theorem closure_shape_compact (r d N : ℝ) : IsCompact (closure (shape r d N)) :=
  (((isCompact_closedBall (0:ℂ) r).union
    ((isCompact_closedBall (0:ℂ) N).inter_right (isClosed_le continuous_const continuous_im))).union
      (isCompact_closedBall (1:ℂ) r)).of_isClosed_subset isClosed_closure (closure_shape_subset _ _ _)

/-- Strictly enlarging the two collars and the central radius and
lowering its positive clearance buffers the closure in H. -/
theorem closure_shape_buffer {r d N r' d' N' : ℝ}
    (hr : r<r') (hd : d'<d) (hN : N<N') :
    closure (shape r d N)∩H⊆shape r' d' N' := by
  rintro z ⟨hz,hH⟩
  rcases closure_shape_subset _ _ _ hz with ((h0|hC)|h1)
  · exact Or.inl (Or.inl ⟨closedBall_subset_ball hr h0,hH⟩)
  · exact Or.inl (Or.inr ⟨closedBall_subset_ball hN hC.1,hd.trans_le hC.2⟩)
  · exact Or.inr ⟨closedBall_subset_ball hr h1,hH⟩

/-- Every real contact belongs to one of the prescribed small
launch intervals. -/
theorem real_contact {r d N x : ℝ} (hd : 0<d) (hx : (x:ℂ)∈closure (shape r d N)) :
    x∈Icc (-r) r∨x∈Icc (1-r) (1+r) := by
  rcases closure_shape_subset _ _ _ hx with ((h0|hC)|h1)
  · left
    rw [mem_closedBall_zero_iff,norm_real,Real.norm_eq_abs,abs_le] at h0
    exact h0
  · exact (hd.not_ge (by simpa using hC.2)).elim
  · right
    rw [mem_closedBall,dist_eq_norm,←ofReal_one,←ofReal_sub,norm_real,Real.norm_eq_abs,abs_le] at h1
    exact ⟨by linarith [h1.1],by linarith [h1.2]⟩

/-- Both small real launch intervals are actual contacts. -/
theorem launch_contacts (r d N : ℝ) :
    Ioo (-r) r∪Ioo (1-r) (1+r)⊆{x : ℝ | (x:ℂ)∈closure (shape r d N)} := by
  intro x hx
  rcases hx with h0|h1
  · apply closure_mono (show cap 0 r⊆shape r d N from fun z hz=>Or.inl (Or.inl hz))
    apply InteractingSLE.subset_closure_ball_inter_H (0:ℂ) r
    refine ⟨?_,by simp [QuantumZipper.Hbar]⟩
    rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs,abs_lt]
    exact h0
  · apply closure_mono (show cap 1 r⊆shape r d N from fun z hz=>Or.inr hz)
    apply InteractingSLE.subset_closure_ball_inter_H (1:ℂ) r
    refine ⟨?_,by simp [QuantumZipper.Hbar]⟩
    rw [mem_ball,dist_eq_norm,←ofReal_one,←ofReal_sub,norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith [h1.1,h1.2]

/-- Any genuine common conformal chart escapes a compact subset
of its image along every finite real half-plane access. -/
theorem escape_compact {F : ℂ→ℂ} {V : Window}
    (hF : IsConformalBijection F H (points V)) (x : ℝ)
    {K : Set ℂ} (hKV : K⊆points V) (hK : IsCompact K) :
    ∀ᶠ z in 𝓝[H] (x:ℂ),F z∉K := by
  let G := Function.invFunOn F H
  have hG := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H hF
  have hK' : IsCompact (G '' K) := hK.image_of_continuousOn (hG.1.continuousOn.mono hKV)
  have hx : (x:ℂ)∉G '' K := by
    rintro ⟨w,hw,he⟩
    have h := hG.2.mapsTo (hKV hw)
    rw [he] at h
    simpa [QuantumZipper.H] using h
  filter_upwards [self_mem_nhdsWithin (s:=H) (a:=(x:ℂ)),
    nhdsWithin_le_nhds (hK'.isClosed.isOpen_compl.mem_nhds hx)] with z hz hAvoid
  intro h
  exact hAvoid ⟨F z,h,hF.2.injOn.leftInvOn_invFunOn hz⟩

/-- A fixed pair of open shapes, with the observation strictly
buffered in the larger shape in H. -/
def corridor (r d N : ℝ) (F : ℂ→ℂ) (a : ℂ→ℝ) : Corridor :=
  ⟨⟨shape (2*r) (d/2) (N+1),isOpen_shape _ _ _⟩,
    ⟨shape r d N,isOpen_shape _ _ _⟩,0,1,F,a⟩

theorem corridor_fits_into {r d N : ℝ} (hr : 0<r) (hr1 : r<1/2)
    (hd : 0<d) (hdr : d<r/2) (hN : 2≤N)
    {F : ℂ→ℂ} {a : ℂ→ℝ} {V : Window}
    (hV : Greenian V) (hF : DifferentiableOn ℂ F H) (hFi : InjOn F H)
    (hFm : MapsTo F H (points V)) (ha : Lift H F a)
    (hEscape : ∀ t ∈ Ioo (-(2*r)) (2*r) ∪ Ioo (1-2*r) (1+2*r),
      ∀ K⊆points V,IsCompact K→∀ᶠ z in 𝓝[H] (t:ℂ),F z∉K) : (corridor r d N F a).fits V := by
  let C := corridor r d N F a
  have hOut : points C.outer⊆H := shape_subset_H (by positivity : 0<d/2)
  have hObs : points C.obs⊆H := shape_subset_H hd
  have hBuf : closure (points C.obs)∩H⊆points C.outer :=
    closure_shape_buffer (by linarith : r<2*r) (by linarith : d/2<d) (by linarith : N<N+1)
  have hObsOut : points C.obs⊆points C.outer := fun z hz=>hBuf ⟨subset_closure hz,hObs hz⟩
  have hContact : Ioo (-r) r∪Ioo (1-r) (1+r)⊆C.contacts := launch_contacts r d N
  have hInt := interior_maximal hContact (isOpen_Ioo.union isOpen_Ioo)
  refine ⟨hV,shape_region (by linarith : 0<2*r) (by linarith : 2*r<1)
    (by positivity : 0<d/2) (by linarith : d/2<2*r/2) (by linarith : 2≤N+1),
    hOut,shape_region hr (by linarith) hd hdr hN,closure_shape_compact _ _ _,
    hBuf,hObsOut,by norm_num [C,corridor],hInt (Or.inl ⟨by linarith,hr⟩),
    hInt (Or.inr ⟨by linarith,by linarith⟩),hF.mono hOut,
    hFi.mono hOut,hFm.mono_left hOut,
    ⟨ha.1.mono hOut,fun z hz=>ha.2 z (hOut hz)⟩,?_⟩
  intro x hx
  have hC := real_contact hd hx
  refine ⟨r/2,by positivity,?_ ,?_⟩
  · intro z hz
    rcases hC with h0|h1
    · apply Or.inl
      apply Or.inl
      refine ⟨?_,hz.2⟩
      have hDist : dist (x:ℂ) (0:ℂ)≤r := by
        rw [dist_zero_right,norm_real,Real.norm_eq_abs,abs_le];exact h0
      exact mem_ball.2 (by linarith [dist_triangle z (x:ℂ) 0,mem_ball.1 hz.1])
    · apply Or.inr
      refine ⟨?_,hz.2⟩
      have hDist : dist (x:ℂ) (1:ℂ)≤r := by
        rw [dist_eq_norm,←ofReal_one,←ofReal_sub,norm_real,Real.norm_eq_abs,abs_le]
        constructor <;> linarith [h1.1,h1.2]
      exact mem_ball.2 (by linarith [dist_triangle z (x:ℂ) 1,mem_ball.1 hz.1])
  · intro t ht K hKV hK
    apply hEscape t _ K hKV hK
    rcases hC with h0|h1
    · exact Or.inl ⟨by linarith [ht.1,h0.1],by linarith [ht.2,h0.2]⟩
    · exact Or.inr ⟨by linarith [ht.1,h1.1],by linarith [ht.2,h1.2]⟩

/-- The original full-image specialization. -/
theorem corridor_fits {r d N : ℝ} (hr : 0<r) (hr1 : r<1/2)
    (hd : 0<d) (hdr : d<r/2) (hN : 2≤N)
    {F : ℂ→ℂ} {a : ℂ→ℝ} {V : Window}
    (hV : Greenian V) (hF : IsConformalBijection F H (points V))
    (ha : Lift H F a) : (corridor r d N F a).fits V :=
  corridor_fits_into hr hr1 hd hdr hN hV hF.1 hF.2.injOn hF.2.mapsTo ha
    fun t _ K hKV hK=>escape_compact hF t hKV hK

theorem corridor_mean_matches {r d N k : ℝ} (hr : 0<r) (hd : 0<d)
    {F : ℂ→ℂ} {a m : ℂ→ℝ} {b : Steps}
    (hLeft : ∀ x∈Ioo (-(2*r)) (2*r),
      Tendsto (fun z=>m (F z)-chi k*a z-b.mean z) (𝓝[H] (x:ℂ)) (𝓝 0))
    (hRight : ∀ x∈Ioo (1-2*r) (1+2*r),
      Tendsto (fun z=>m (F z)-chi k*a z-b.mean z) (𝓝[H] (x:ℂ)) (𝓝 0)) :
    ∀ x∈(corridor r d N F a).contacts,∃ ε>0,∀ t∈Ioo (x-ε) (x+ε),
      Tendsto (fun z=>m (F z)-chi k*a z-b.mean z) (𝓝[H] (t:ℂ)) (𝓝 0) := by
  intro x hx
  refine ⟨r/2,by positivity,?_⟩
  intro t ht
  rcases real_contact hd hx with h0|h1
  · exact hLeft t ⟨by linarith [h0.1,ht.1],by linarith [h0.2,ht.2]⟩
  · exact hRight t ⟨by linarith [h1.1,ht.1],by linarith [h1.2,ht.2]⟩

/-- Countable shape selection covers any compact portion of the
two local graph paths with no real contacts except their starts.
The small launch radius is chosen first, then the positive
clearance of the remaining compact set fixes the central cutoff. -/
theorem exists_countable_shape {K : Set ℂ} (hK : IsCompact K)
    (hKH : K⊆H∪{(0:ℂ),1}) {ε : ℝ} (hε : 0<ε) :
    ∃ (r d : ℚ) (N : ℕ),0<(r:ℝ) ∧ (r:ℝ)<min ε (1/2) ∧
      0<(d:ℝ) ∧ (d:ℝ)<(r:ℝ)/2 ∧ 2≤(N:ℝ) ∧
      K∩H⊆shape r d N := by
  obtain ⟨r,hr,hrε⟩ := exists_rat_btwn (lt_min hε (by norm_num : (0:ℝ)<1/2))
  let L := K∩(ball (0:ℂ) (r:ℝ)∪ball 1 (r:ℝ))ᶜ
  have hL : IsCompact L := hK.inter_right (isOpen_ball.union isOpen_ball).isClosed_compl
  have hLH : L⊆H := by
    intro z hz
    rcases hKH hz.1 with h|h
    · exact h
    · have hz' : z=0∨z=1 := by simpa using h
      rcases hz' with rfl|rfl
      · exact (hz.2 (Or.inl (mem_ball_self hr))).elim
      · exact (hz.2 (Or.inr (mem_ball_self hr))).elim
  obtain ⟨μ,hμ,hμL⟩ : ∃ μ>0,∀ z∈L,μ≤z.im := by
    by_cases hne : L.Nonempty
    · obtain ⟨z,hz,hmin⟩ := hL.exists_isMinOn hne continuous_im.continuousOn
      exact ⟨z.im,hLH hz,fun w hw=>hmin hw⟩
    · exact ⟨1,one_pos,fun w hw=>(hne ⟨w,hw⟩).elim⟩
  obtain ⟨d,hd,hdμ⟩ := exists_rat_btwn (lt_min (half_pos hr) hμ)
  obtain ⟨M,hM⟩ := hK.bddAbove_image continuous_norm.continuousOn
  obtain ⟨N,hN⟩ := exists_nat_gt (max 2 M)
  refine ⟨r,d,N,hr,hrε,hd,hdμ.trans_le (min_le_left _ _),(le_max_left _ _).trans hN.le,?_⟩
  rintro z ⟨hz,hzH⟩
  by_cases h0 : z∈ball (0:ℂ) (r:ℝ)
  · exact Or.inl (Or.inl ⟨h0,hzH⟩)
  by_cases h1 : z∈ball (1:ℂ) (r:ℝ)
  · exact Or.inr ⟨h1,hzH⟩
  have hzL : z∈L := ⟨hz,fun h=>h.elim h0 h1⟩
  refine Or.inl (Or.inr ⟨?_,?_⟩)
  · rw [mem_ball_zero_iff]
    exact (hM (mem_image_of_mem _ hz)).trans_lt ((le_max_right _ _).trans_lt hN)
  · exact (hdμ.trans_le (min_le_right _ _)).trans_le (hμL z hzL)

end IGBlueprint.Lib.N27_5CorridorShape

#print axioms IGBlueprint.Lib.N27_5CorridorShape.shape_region
#print axioms IGBlueprint.Lib.N27_5CorridorShape.closure_shape_buffer
#print axioms IGBlueprint.Lib.N27_5CorridorShape.escape_compact

#print axioms IGBlueprint.Lib.N27_5CorridorShape.corridor_fits
#print axioms IGBlueprint.Lib.N27_5CorridorShape.exists_countable_shape
