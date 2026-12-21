import IGBlueprint.Lib.N4_6LandingDensity
import IGBlueprint.Lib.N62_4SimpleCapacity

set_option autoImplicit false
noncomputable section
open Set Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4

/-- Every finite retained prefix of an infinite generated stage has a
last real contact, possibly its initial opening. -/
theorem exists_last_real {a : Stage} (hg : a.generated) {t : ℝ≥0} :
    ∃ x∈Icc 0 t,(a.η x).im=0 ∧ ∀ u∈Ioc x t,(a.η u).im≠0 := by
  let K := Icc (0:ℝ≥0) t ∩ {u | (a.η u).im=0}
  have hK : IsCompact K := isCompact_Icc.inter_right
    (isClosed_eq (Complex.continuous_im.comp (N2_5.continuous_eta_of_generated hg)) continuous_const)
  have h0 : (0:ℝ≥0)∈K := ⟨⟨le_rfl,by positivity⟩,by change (a.η 0).im=0; rw [hg.1.1]; simp⟩
  obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn ⟨0,h0⟩ continuous_id.continuousOn
  refine ⟨x,hx.1,hx.2,?_⟩
  intro u hu he
  exact hu.1.not_ge (hmax (show u∈K from ⟨⟨by positivity,hu.2⟩,he⟩))

/-- Synchronization of the two actual capacity clocks on an agreed
prefix transports genuine landing-end status, provided the second
physical bank has the indicated common cumulative reading. -/
theorem matched_landing_of_capacity {a b : Stage} {w₁ w₂ : Word}
    (hb : N2_8.SimpleStage b) (htop : b.life=⊤)
    {P Q : ℝ≥0} {φ : ℝ≥0→ℝ≥0}
    (hφ : StrictMonoOn φ (Icc 0 P))
    (hφm : MapsTo φ (Icc 0 P) (Icc 0 Q))
    (hφs : SurjOn φ (Icc 0 P) (Icc 0 Q)) (hφ0 : φ 0=0)
    (hreal : ∀ r∈Icc 0 P,(a.η r).im=0 ↔ (b.η (φ r)).im=0)
    {s : Side} {v : ℝ} {t : ℝ≥0} (ht : t≤P)
    (hland : a.landingEnd w₁ s v t)
    (hbank : (b.η (φ t)).re∈s.ray)
    (hmark : (b.η (φ t)).re∉w₂.marks)
    (hcum : w₂.cum s |(b.η (φ t)).re|=v) :
    b.landingEnd w₂ s v (φ t) := by
  obtain ⟨-,hrec,-,-,u,hu,hint⟩ := hland
  have htI : t∈Icc 0 P := ⟨by positivity,ht⟩
  have huI : u∈Icc 0 P := ⟨by positivity,hu.le.trans ht⟩
  have hφt : 0<φ t := by
    rw [←hφ0]
    exact hφ ⟨le_rfl,by positivity⟩ htI (lt_of_le_of_lt (by positivity) hu)
  have htL : (φ t:ℝ≥0∞)<b.life := by rw [htop]; exact ENNReal.coe_lt_top
  obtain ⟨s',hs'⟩ := hb.2.1 (φ t) hφt htL ((hreal t htI).mp hrec.1)
  have hEq : s'=s := by
    have hh := hs'.2.1
    cases s' <;> cases s <;> simp [Side.ray,Side.sign] at hh hbank ⊢ <;> linarith
  subst s'
  refine ⟨htL,hs',hmark,hcum,φ u,hφ huI htI hu,?_⟩
  intro r hr hz
  have hrI : r∈Icc 0 Q := ⟨by positivity,hr.2.le.trans (hφm htI).2⟩
  obtain ⟨z,hzI,rfl⟩ := hφs hrI
  have huz : u<z := by
    by_contra! hn
    exact hr.1.not_ge (hφ.monotoneOn hzI huI hn)
  have hzt : z<t := by
    by_contra! hn
    exact hr.2.not_ge (hφ.monotoneOn htI hzI hn)
  exact hint z ⟨huz,hzt⟩ ((hreal z hzI).mpr hz)

end IGBlueprint.Lib.N62_4
