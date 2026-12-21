import IGBlueprint.Lib.N28_2PairedRepresentatives
import IGBlueprint.Lib.N28_2RecruitedField
import IGBlueprint.Lib.N28_2ContactSheets

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The deterministic two-visit assembly uses actual full ordinary
samples recruited for the two representative intervals. The common
sheet test is chosen from the prescribed countable family after the
physical contact is specified. -/
theorem two_visit_of_recruited_samples {p : Seed} (hk : flowing p.q) (hχ : chi p.q≠0)
    {U Q V₁ V₂ O₁ O₂ : Window} {h : Fld U} {l l₁ l₂ : Sheet}
    (hQ : Q≤U) (hO₁ : O₁≤U) (hO₂ : O₂≤U) (hV₁ : V₁≠⊤) (hV₂ : V₂≠⊤)
    (hOV₁ : O₁≤V₁) (hOV₂ : O₂≤V₂)
    (hl : l.«over» Q) (hl₁ : l₁.«over» O₁) (hl₂ : l₂.«over» O₂)
    (hlz : l.z=l₁.z) (hlz₂ : l.z=l₂.z)
    {z₁ z₂ : ℂ} {β₁ β₂ : ℝ} {y₁ : MaxPair (around V₁ z₁)} {y₂ : MaxPair (around V₂ z₂)}
    (hfield₁ : moveField O₁ (-z₁) (-β₁*chi p.q) y₁.2=l₁.field O₁ p h)
    (hfield₂ : moveField O₂ (-z₂) (-β₂*chi p.q) y₂.2=l₂.field O₂ p h)
    {a b : Passage} {s t r w i j R W I J : ℝ} (T : GatePair→Set HField)
    (hdense : ℕ→ℂ) (hd : denseList U hdense)
    (hpair : a.pairedAt b s t) (hsQ : a.pos s∈points Q)
    (hmark₁ : l₁.log (a.pos s)=l.log (a.pos s)) (hmark₂ : l₂.log (b.pos t)=l.log (b.pos t))
    (ha : ContinuousOn a.pos a.I) (hb : ContinuousOn b.pos b.I)
    (hia : OrdConnected a.I) (hib : OrdConnected b.I)
    (hrs : r<s) (hsw : s<w) (hrw : Icc r w⊆a.I)
    (hit : i<t) (htj : t<j) (hij : Icc i j⊆b.I) :
    let A := Passage.ray V₁ z₁ y₁.1 p.q β₁
    let B := Passage.ray V₂ z₂ y₂.1 p.q β₂
    let h₁ := moveField V₁ (-z₁) (-β₁*chi p.q) y₁.2
    let h₂ := moveField V₂ (-z₂) (-β₂*chi p.q) y₂.2
    a.offset=A.offset → b.offset=B.offset →
    ContinuousOn A.pos A.I → ContinuousOn B.pos B.I → OrdConnected A.I → OrdConnected B.I →
    A.freshInterval R W → B.freshInterval I J → A.earlier W⊆points O₁ → B.earlier J⊆points O₂ →
    a.agreesOn A p.q r w R W → b.agreesOn B p.q i j I J →
    (∀ u∈A.I,A.pos u=Ray.atPoint V₁ z₁ y₁.1 u) →
    (∀ v∈B.I,B.pos v=Ray.atPoint V₂ z₂ y₂.1 v) →
    (∀ n : ℕ,∀ ρ : ℚ,∀ b₁ b₂ : Fin 2,∀ j₁ j₂ : ℤ,
      let S := ballWin (hdense n) (ρ:ℝ)
      let L := translatedSheet z₁ b₁ j₁
      let K := translatedSheet z₂ b₂ j₂
      S≤V₁ → S≤V₂ → L.«over» S → K.«over» S →
      L.field S (.flow p.q 0 0) h₁=K.field S (.flow p.q 0 0) h₂ →
      ∀ u v,A.freshAt B u v → A.pos u∈points S →
        L.marked V₁ y₁.1 u 0 → K.marked V₂ y₂.1 v 0 →
        LocalRule p.q T (L.field S (.flow p.q 0 0) h₁) A B u v) →
    LocalRule p.q T (l.field Q p h) a b s t := by
  intro A B h₁ h₂ hoffA hoffB hA hB hiA hiB hAf hBf hAear hBear heA heB hposA hposB hTest
  obtain ⟨u,hu,⟨M⟩⟩ := localClock_of_fresh_agreement hrs hsw hrw (ha.mono hrw) hpair.1 hAf heA
  obtain ⟨v,hv,⟨N⟩⟩ := localClock_of_fresh_agreement hit htj hij (hb.mono hij) hpair.2.1 hBf heB
  have huI := hAf.2.1 (Ioo_subset_Icc_self hu)
  have hvI := hBf.2.1 (Ioo_subset_Icc_self hv)
  have hAu := hAf.2.2 u (Ioo_subset_Icc_self hu)
  have hBv := hBf.2.2 v (Ioo_subset_Icc_self hv)
  have hx := M.pos_center
  have hy := N.pos_center.trans hpair.2.2.symm
  have hpO₁ : a.pos s∈points O₁ := hx ▸ hAear (subset_closure ⟨u,⟨huI,hu.2.le⟩,rfl⟩)
  have hpO₂ : a.pos s∈points O₂ := hy ▸ hBear (subset_closure ⟨v,⟨hvI,hv.2.le⟩,rfl⟩)
  have hsU := hQ hsQ
  have hmark₂' : l₂.log (a.pos s)=l.log (a.pos s) := by rwa [hpair.2.2]
  have hNear₁ := sheet_eq_near hl₁ hl hpO₁ hsQ hlz.symm hmark₁
  have hNear₂ := sheet_eq_near hl₂ hl hpO₂ hsQ hlz₂.symm hmark₂'
  let C := {x : ℂ | (x∈points O₁ ∧ x∈points Q ∧ l₁.log x=l.log x) ∧
    (x∈points O₂ ∧ x∈points Q ∧ l₂.log x=l.log x)}
  have hC : C ∈ 𝓝 (a.pos s) := hNear₁.and hNear₂
  let α := Ray.logPath (around V₁ z₁) y₁.1 u
  let ξ := Ray.logPath (around V₂ z₂) y₂.1 v
  have hα : Complex.exp α=a.pos s-z₁ := by
    have he : Complex.exp α+z₁=a.pos s := by
      simpa [A,Passage.ray,Passage.fromRay,Passage.logLine,Passage.project,deck,α] using hx
    exact eq_sub_of_add_eq he
  have hξ : Complex.exp ξ=a.pos s-z₂ := by
    have he : Complex.exp ξ+z₂=a.pos s := by
      simpa [B,Passage.ray,Passage.fromRay,Passage.logLine,Passage.project,deck,ξ] using hy
    exact eq_sub_of_add_eq he
  obtain ⟨n,ρ,b₁,b₂,j₁,j₂,hS,hρ,hScl,hSU,hL,hK,hαL,hξK⟩ := exists_contact_sheets hd hsU hC hα hξ
  let S := ballWin (hdense n) (ρ:ℝ)
  let L := translatedSheet z₁ b₁ j₁
  let K := translatedSheet z₂ b₂ j₂
  have hSC : points S⊆C := subset_closure.trans hScl
  have hSO₁ : S≤O₁ := fun x hx => (hSC hx).1.1
  have hSO₂ : S≤O₂ := fun x hx => (hSC hx).2.1
  have hSQ : S≤Q := fun x hx => (hSC hx).1.2.1
  have hEq₁ : L.field S (.flow p.q 0 0) h₁=restrictField S (l.field Q p h) :=
    recruited_field_on_subwindow hk hV₁ hO₁ hQ hSQ hSO₁ hOV₁ hl₁ hl
      (fun x hx => (hSC hx).1.2.2) hfield₁
  have hEq₂ : K.field S (.flow p.q 0 0) h₂=restrictField S (l.field Q p h) :=
    recruited_field_on_subwindow hk hV₂ hO₂ hQ hSQ hSO₂ hOV₂ hl₂ hl
      (fun x hx => (hSC hx).2.2.2) hfield₂
  have hLA : L.marked V₁ y₁.1 u 0 := by
    change L.log (Ray.atPoint V₁ z₁ y₁.1 u)=deck 0 α
    rw [← hposA u huI,hx]
    simpa [deck] using hαL
  have hKB : K.marked V₂ y₂.1 v 0 := by
    change K.log (Ray.atPoint V₂ z₂ y₂.1 v)=deck 0 ξ
    rw [← hposB v hvI,hy]
    simpa [deck] using hξK
  have hPair : A.freshAt B u v := ⟨hAu,hBv,hx.trans hy.symm⟩
  have hR := hTest n ρ b₁ b₂ j₁ j₂ (hSO₁.trans hOV₁) (hSO₂.trans hOV₂) hL hK
    (hEq₁.trans hEq₂.symm) u v hPair (hx.symm ▸ hS) hLA hKB
  rw [hEq₁] at hR
  exact localRule_of_restrict hSQ (localRule_of_fresh_representatives M N hχ hoffA hoffB ha hb hA hB
    hia hib hiA hiB hpair ⟨hAu.1,hBv.1,hPair.2.2⟩ hR)

end IGBlueprint.Lib.N28_2
