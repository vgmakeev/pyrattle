# GitHub metadata

## About

Rattle-style formal verification for Python with AnTT. Check contracts, loops and API call order with JSON diagnostics for developers and AI agents.

## Topics

`rattle` `anthropic-rattle` `antt` `formal-verification` `python` `pydantic` `ai-agents` `static-analysis` `design-by-contract` `ty` `ruff` `uv`

## Release summary

PyRattle uses AnTT, the proof checker behind Anthropic’s Rattle, to verify contracts on a restricted subset of typed Python before deployment. It can check that a handler commits a transaction before sending a webhook, assuming the adapter honors its declared contracts. The example suite covers 118 functions across 44 modules, with replayable proofs for the emitted intermediate representation and JSON diagnostics for developers and AI agents.
