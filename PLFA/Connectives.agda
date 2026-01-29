module PLFA.Connectives where

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl)
open Eq.≡-Reasoning
open import Data.Nat using (ℕ)
open import Function using (_∘_)
open import PLFA.Isomorphism using (_≃_; _≲_; extensionality; _⇔_; const)
open PLFA.Isomorphism.≃-Reasoning

record _×_ (A B : Set) : Set where
    constructor ⟨_,_⟩
    field
        proj₁ : A
        proj₂ : B

open _×_

η-× : ∀ {A B : Set} (w : A × B) → ⟨ proj₁ w , proj₂ w ⟩ ≡ w
η-× w = refl

infixr 2 _×_

×-comm : ∀ {A B : Set} → A × B ≃ B × A
×-comm = record
    {
        to = λ{ ⟨ x , y ⟩ → ⟨ y , x ⟩ };
        from = λ{ ⟨ y , x ⟩ → ⟨ x , y ⟩ };
        from∘to = const refl;
        to∘from = const refl
    }

×-assoc : ∀ {A B C : Set} → (A × B) × C ≃ A × (B × C)
×-assoc =
  record
    { to      = λ{ ⟨ ⟨ x , y ⟩ , z ⟩ → ⟨ x , ⟨ y , z ⟩ ⟩ }
    ; from    = λ{ ⟨ x , ⟨ y , z ⟩ ⟩ → ⟨ ⟨ x , y ⟩ , z ⟩ }
    ; from∘to = λ{ w → refl }
    ; to∘from = λ{ w → refl }
    }

-- Exercise `⇔≃×`
⇔≃× : ∀ {A B : Set} → (A ⇔ B) ≃ (A → B) × (B → A)
⇔≃× = record
    {
        to = λ w → ⟨ _⇔_.to w , _⇔_.from w ⟩;
        from = λ w → record
            {
                to = proj₁ w;
                from = proj₂ w
            };
        from∘to = λ w → refl;
        to∘from = λ w → refl
    }

record ⊤ : Set where
    constructor tt

η-⊤ : ∀ (w : ⊤) → tt ≡ w
η-⊤ w = refl

truth : ⊤
truth = _

⊤-identity-l : ∀ {A : Set} → ⊤ × A ≃ A
⊤-identity-l = record
    {
        to = λ{ ⟨ tt , a ⟩ → a};
        from = λ{ a → ⟨ tt , a ⟩};
        from∘to = const refl;
        to∘from = const refl
    }

⊤-identity-r : ∀ {A : Set} → A × ⊤ ≃ A
⊤-identity-r {A} = ≃-begin (A × ⊤) ≃⟨ ×-comm ⟩ (⊤ × A) ≃⟨ ⊤-identity-l ⟩ A ≃-∎

data _⊎_ (A B : Set) : Set where
    inj₁ : A → A ⊎ B
    inj₂ : B → A ⊎ B

case-⊎ : ∀ {A B C : Set} → (A → C) → (B → C) → A ⊎ B → C
case-⊎ f g (inj₁ x) = f x
case-⊎ f g (inj₂ x) = g x

η-⊎ : ∀ {A B : Set} (w : A ⊎ B) → case-⊎ inj₁ inj₂ w ≡ w
η-⊎ (inj₁ x) = refl
η-⊎ (inj₂ x) = refl

uniq-⊎ : ∀ {A B C : Set} (h : A ⊎ B → C) (w : A ⊎ B) → case-⊎ (h ∘ inj₁) (h ∘ inj₂) w ≡ h w
uniq-⊎ h (inj₁ x) = refl
uniq-⊎ h (inj₂ x) = refl

infixr 1 _⊎_

-- Exercise `⊎-comm`
⊎-comm : ∀ {A B : Set} → A ⊎ B ≃ B ⊎ A
⊎-comm = record
    {
        to = λ{ (inj₁ a) → (inj₂ a)
              ; (inj₂ b) → (inj₁ b) };
        from = λ{ (inj₁ b) → (inj₂ b)
                ; (inj₂ a) → (inj₁ a) };
        from∘to = λ{ (inj₁ a) → refl
                   ; (inj₂ b) → refl };
        to∘from = λ{ (inj₁ b) → refl
                   ; (inj₂ a) → refl }
    }

-- Exercise `⊎-assoc`
⊎-assoc : ∀ {A B C : Set} → (A ⊎ B) ⊎ C ≃ A ⊎ (B ⊎ C)
⊎-assoc = record
    {
        to = λ{ (inj₁ (inj₁ a)) → (inj₁ a)
              ; (inj₁ (inj₂ b)) → (inj₂ (inj₁ b))
              ; (inj₂ c)        → (inj₂ (inj₂ c)) };
        from = λ{ (inj₁ a)        → (inj₁ (inj₁ a))
                ; (inj₂ (inj₁ b)) → (inj₁ (inj₂ b))
                ; (inj₂ (inj₂ c)) → (inj₂ c) };
        from∘to = λ{ (inj₁ (inj₁ a)) → refl
                   ; (inj₁ (inj₂ b)) → refl
                   ; (inj₂ c)        → refl };
        to∘from = λ{ (inj₁ a)        → refl
                   ; (inj₂ (inj₁ b)) → refl
                   ; (inj₂ (inj₂ c)) → refl }
    }

data ⊥ : Set where
    -- no clauses

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

uniq-⊥ : ∀ {C : Set} (h : ⊥ → C) (w : ⊥) → ⊥-elim w ≡ h w
uniq-⊥ h ()

-- Exercise `⊥-identity-l`
⊥-identity-l : ∀ {A : Set} → ⊥ ⊎ A ≃ A
⊥-identity-l = record
    {
        to = λ{ (inj₁ ())
              ; (inj₂ a) → a };
        from = λ a → inj₂ a;
        from∘to = λ{ (inj₁ ())
                   ; (inj₂ a) → refl };
        to∘from = λ a → refl
    }

-- Exercise `⊥-identity-r`
⊥-identity-r : ∀ {A : Set} → A ⊎ ⊥ ≃ A
⊥-identity-r {A} = ≃-begin (A ⊎ ⊥) ≃⟨ ⊎-comm ⟩ (⊥ ⊎ A) ≃⟨ ⊥-identity-l ⟩ A ≃-∎

→-elim : ∀ {A B : Set} → (A → B) → A → B
→-elim L M = L M

η-→ : ∀ {A B : Set} (f : A → B) → (λ (x : A) → f x) ≡ f
η-→ f = refl

currying' : ∀ {A B C : Set} → (A → B → C) ≃ ((A × B) → C)
currying' = record
    {
        to = λ f → (λ{ ⟨ x , y ⟩ → f x y });
        from = λ g → ( λ x y → g ⟨ x , y ⟩ );
        from∘to = λ f → refl;
        to∘from = λ g → refl
    }

→-distrib-⊎ : ∀ {A B C : Set} → (A ⊎ B → C) ≃ ((A → C) × (B → C))
→-distrib-⊎ = record
    {
        to   = λ f → ⟨ f ∘ inj₁ , f ∘ inj₂ ⟩;
        from = λ p → λ{ (inj₁ a) → proj₁ p a
                      ; (inj₂ b) → proj₂ p b };
        -- ∀ (f : A ⊎ B → C) → from (to f) ≡ f
        -- extensionality : ∀ {A B : Set} {f g : A → B} → (∀ (x : A) → f x ≡ g x) → f ≡ g
        from∘to = λ f → extensionality λ{ (inj₁ a) → refl; (inj₂ b) → refl};
        to∘from = λ g → refl
    }

→-distrib-× : ∀ {A B C : Set} → (A → B × C) ≃ (A → B) × (A → C)
→-distrib-× = record
    { to      = λ f → ⟨ proj₁ ∘ f , proj₂ ∘ f ⟩
    ; from    = λ p a → ⟨ proj₁ p a , proj₂ p a ⟩
    ; from∘to = λ f → refl
    ; to∘from = λ p → refl
    }

×-distrib-⊎ : ∀ {A B C : Set} → (A ⊎ B) × C ≃ (A × C) ⊎ (B × C)
×-distrib-⊎ = record
    { to      = λ{ ⟨ inj₁ a , c ⟩ → inj₁ ⟨ a , c ⟩
                 ; ⟨ inj₂ b , c ⟩ → inj₂ ⟨ b , c ⟩}
    ; from    = λ{ (inj₁ p) → ⟨ inj₁ (proj₁ p) , proj₂ p ⟩
                 ; (inj₂ p) → ⟨ inj₂ (proj₁ p) , proj₂ p ⟩}
    ; from∘to = λ{ ⟨ inj₁ a , c ⟩ → refl
                 ; ⟨ inj₂ b , c ⟩ → refl}
    ; to∘from = λ{ (inj₁ p) → refl
                 ; (inj₂ p) → refl}
    }

⊎-distrib-× : ∀ {A B C : Set} → (A × B) ⊎ C ≲ (A ⊎ C) × (B ⊎ C)
⊎-distrib-× = record
    { to      = λ{ (inj₁ p) → ⟨ inj₁ (proj₁ p) , inj₁ (proj₂ p) ⟩
                 ; (inj₂ c) → ⟨ inj₂ c , inj₂ c ⟩}
    ; from    = λ{ ⟨ inj₁ a , inj₁ b ⟩ → (inj₁ ⟨ a , b ⟩)
                 ; ⟨ inj₁ a , inj₂ c ⟩ → (inj₂ c)
                 ; ⟨ inj₂ c , _ ⟩      → (inj₂ c)}
    ; from∘to = λ{ (inj₁ p) → refl
                 ; (inj₂ c) → refl}
    }

-- Exercise `⊎-weak-×`
⊎-weak-× : ∀ {A B C : Set} → (A ⊎ B) × C → A ⊎ (B × C)
⊎-weak-× ⟨ inj₁ a , c ⟩ = inj₁ a
⊎-weak-× ⟨ inj₂ b , c ⟩ = inj₂ ⟨ b , c ⟩

-- Exercise `⊎×-implies-×⊎`
⊎×-implies-×⊎ : ∀ {A B C D : Set} → (A × B) ⊎ (C × D) → (A ⊎ C) × (B ⊎ D)
⊎×-implies-×⊎ (inj₁ ⟨ a , b ⟩) = ⟨ inj₁ a , inj₁ b ⟩
⊎×-implies-×⊎ (inj₂ ⟨ c , d ⟩) = ⟨ inj₂ c , inj₂ d ⟩

-- the converse does not hold
-- (⊤ ⊎ ⊥) × (⊥ ⊎ ⊤) holds, but (⊤ × ⊥) ⊎ (⊤ × ⊥) does not