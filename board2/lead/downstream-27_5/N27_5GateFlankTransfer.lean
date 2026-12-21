import IGBlueprint.Lib.N27_5GateNormalization
import IGBlueprint.Lib.N59_2ReflectedInverse
import IGBlueprint.Lib.N4_1Refl
import IGBlueprint.Lib.N27_5GroundedBank
import IGBlueprint.Lib.N27_5GateData

/-! The common chart's flank values are transported from the
actual earlier grounded bank and the union mean. The positive
analytic transition allows the entire upper-half-plane approach
filter to be read, including arbitrary nonvertical approaches. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Classical ComplexConjugate N25Bank

namespace IGBlueprint.Lib.N27_5GateFlankTransfer

/-- A holomorphic map real on the diameter has the genuine
conjugation symmetry on the whole disk. -/
theorem conjugate_of_real {T : ℂ→ℂ} {x r : ℝ} (hr : 0<r)
    (hT : DifferentiableOn ℂ T (ball (x:ℂ) r))
    (hReal : ∀ z∈ball (x:ℂ) r,z.im=0→(T z).im=0) :
    ∀ z∈ball (x:ℂ) r,T (conj z)=conj (T z) := by
  let G (z : ℂ) := conj (T (conj z))
  have hG : DifferentiableOn ℂ G (ball (x:ℂ) r) := by
    intro z hz
    have hd := (hT.differentiableAt (isOpen_ball.mem_nhds (N4_1.conj_mem_ball hz))).conj_conj
    rw [conj_conj] at hd
    exact hd.differentiableWithinAt
  have hEq : EqOn T G (ball (x:ℂ) r) := by
    refine (hT.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      (hG.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected (mem_ball_self hr) ?_
    refine N4_1.frequently_real (fun t ht=>?_ ) hr
    simp only [G,conj_ofReal]
    exact (conj_eq_iff_im.2 (hReal _ ht (ofReal_im _))).symm
  intro z hz
  have h := hEq (N4_1.conj_mem_ball hz)
  simpa [G] using h

/-- Transport a complete one-sided limit through a positive
reflected local coordinate change. The inverse chart exists on
a full neighborhood of the target and preserves the upper side. -/
theorem tendsto_of_comp {A : Type*} [TopologicalSpace A] {T : ℂ→ℂ} {g : ℂ→A} {x y r : ℝ}
    (hr : 0<r) (hT : DifferentiableOn ℂ T (ball (x:ℂ) r))
    (hReal : ∀ z∈ball (x:ℂ) r,z.im=0→(T z).im=0)
    (hMap : MapsTo T (ball (x:ℂ) r∩H) H)
    (hxy : T x=(y:ℂ)) {d : ℝ} (hd : 0<d) (hDeriv : deriv T x=(d:ℂ))
    {c : A} (hlim : Tendsto (g∘T) (𝓝[H] (x:ℂ)) (𝓝 c)) :
    Tendsto g (𝓝[H] (y:ℂ)) (𝓝 c) := by
  have hConj := conjugate_of_real hr hT hReal
  obtain ⟨s,hs,hsr,R,hR,_,F,hF,_,_,_,_,hFT,hTF,_,_,_⟩ :=
    N59_2.reflected_inverse_collar hr (show (0:ℝ)<1 by norm_num) hT
      hConj hMap hxy hd hDeriv
  have hFy : F y=x := by rw [←hxy];exact hFT _ (mem_ball_self hs)
  have hFc : Tendsto F (𝓝[H] (y:ℂ)) (𝓝 (x:ℂ)) := by
    rw [←hFy]
    exact ((hF.differentiableAt (ball_mem_nhds _ hR)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hFs : ∀ᶠ w in 𝓝[H] (y:ℂ),F w∈ball (x:ℂ) s :=
    hFc.eventually (ball_mem_nhds _ hs)
  have hWR : ∀ᶠ w in 𝓝[H] (y:ℂ),w∈ball (y:ℂ) R :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hR)
  have hSide : ∀ᶠ w in 𝓝[H] (y:ℂ),F w∈H := by
    filter_upwards [hFs,hWR,self_mem_nhdsWithin (s:=H) (a:=(y:ℂ))] with w hwS hwR hwH
    have hFr := ball_subset_ball hsr.le hwS
    have hTFw := hTF w hwR
    change 0<(F w).im
    by_contra! hn
    rcases lt_or_eq_of_le hn with hneg|hzero
    · have hUpper : conj (F w)∈H := by change 0<(conj (F w)).im;rw [conj_im];linarith
      have hContr : T (conj (F w))∈H :=
        hMap ⟨N4_1.conj_mem_ball hFr,hUpper⟩
      rw [hConj _ hFr,hTFw] at hContr
      change 0<(conj w).im at hContr
      rw [conj_im] at hContr
      exact (not_lt_of_ge (show 0≤w.im from hwH.le)) (by linarith : w.im<0)
    · have hContr := hReal _ hFr hzero
      rw [hTFw] at hContr
      exact (ne_of_gt hwH) hContr
  have hFside : Tendsto F (𝓝[H] (y:ℂ)) (𝓝[H] (x:ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hFc,hSide⟩
  refine (hlim.comp hFside).congr' ?_
  filter_upwards [hWR] with w hw
  change g (T (F w))=g w
  rw [hTF w hw]

/-- The same integer calibration works on each real flank. The
union-versus-individual odd correction and actual grounded-bank
read enter additively, before transporting to the common chart. -/
theorem flank_value {F f T : ℂ→ℂ} {m m₀ a b : ℂ→ℝ} {k θ x r : ℝ} {j : ℤ}
    (hr : 0<r) (hx : (x:ℂ)∈ball (0:ℂ) r) (hx0 : x≠0)
    (hEq : EqOn (F∘T) f (halfDisk r))
    (hOdd : Tendsto (fun z=>m (f z)-m₀ (f z)) (𝓝[H] (x:ℂ)) (𝓝 0))
    (hOwn : Tendsto (fun z=>m₀ (f z)-chi k*b z) (𝓝[H] (x:ℂ))
      (𝓝 ((if x<0 then -lam k else lam k)-θ*chi k)))
    (hLift : Tendsto (fun z=>b z-a (T z)) (𝓝[H] (x:ℂ)) (𝓝 ((j:ℝ)*fullTurn))) :
    Tendsto (fun z=>m (F (T z))-chi k*a (T z)) (𝓝[H] (x:ℂ))
      (𝓝 ((if x<0 then -lam k else lam k)-(θ-(j:ℝ)*fullTurn)*chi k)) := by
  have h := (hOdd.add hOwn).add (hLift.const_mul (chi k))
  rw [zero_add,show (if x<0 then -lam k else lam k)-θ*chi k+
      chi k*((j:ℝ)*fullTurn)=(if x<0 then -lam k else lam k)-(θ-(j:ℝ)*fullTurn)*chi k by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hx)] with z hzH hzB
  have he := hEq ⟨hzH,hzB⟩
  change F (T z)=f z at he
  rw [he]
  ring

end IGBlueprint.Lib.N27_5GateFlankTransfer

#print axioms IGBlueprint.Lib.N27_5GateFlankTransfer.tendsto_of_comp
#print axioms IGBlueprint.Lib.N27_5GateFlankTransfer.flank_value
